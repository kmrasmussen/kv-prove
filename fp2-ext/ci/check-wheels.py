#!/usr/bin/env python3
"""CI: checks that a hash-pinned requirements file installs from wheels alone on Linux x86-64 (no compilation).

    python3 fp2-ext/ci/check-wheels.py REQUIREMENTS OUT_JSON

For every `name==version --hash=sha256:...` line it asks PyPI which file each hash is. It then reports, per CPython
version 3.12 to 3.14, whether every pin has a wheel for manylinux x86_64 among its hashes. It exits 1 if no version
has wheels for all pins. On the pod: pip install --require-hashes --only-binary=:all: -r requirements.txt
"""
import json, re, sys, urllib.error, urllib.request

PYS = ["312", "313", "314"]


def fits(fn: str, py: str) -> bool:
    if not fn.endswith(".whl"):
        return False
    pytag, abi, plat = fn[:-4].split("-")[-3:]
    if plat != "any" and "x86_64" not in plat:
        return False
    if plat != "any" and not ("manylinux" in plat or plat == "linux_x86_64"):
        return False
    tags = pytag.split(".")
    if any(t in ("py3", "py2.py3") or t.startswith("py3") for t in tags):
        return True
    if f"cp{py}" in tags:
        return abi in (f"cp{py}", "abi3", "none") or abi.startswith(f"cp{py}")
    return abi == "abi3" and any(t.startswith("cp3") and int(t[2:]) <= int(py) for t in tags)


def main(req: str, out: str) -> None:
    pins, report = [], {"pins": {}, "python": {}}
    for line in open(req):
        m = re.match(r"^([A-Za-z0-9_.\-]+)==(\S+)\s+(.*)$", line.strip())
        if m:
            pins.append((m[1], m[2], re.findall(r"--hash=sha256:([0-9a-f]{64})", m[3])))
    for name, ver, hashes in pins:
        try:
            with urllib.request.urlopen(f"https://pypi.org/pypi/{name}/{ver}/json", timeout=60) as r:
                files = {u["digests"]["sha256"]: u["filename"] for u in json.load(r)["urls"]}
        except urllib.error.HTTPError as e:
            files = {}
            print(f"{name}=={ver}: PyPI says {e.code}")
        report["pins"][f"{name}=={ver}"] = {h: files.get(h, "NOT ON PYPI") for h in hashes}
    for py in PYS:
        missing = [p for p, hs in report["pins"].items() if not any(fits(fn, py) for fn in hs.values())]
        report["python"][f"3.{py[1:]}"] = {"all_wheels": not missing, "missing": missing}
    json.dump(report, open(out, "w"), indent=2, sort_keys=True)
    for v, r in report["python"].items():
        print(f"python {v}: {'every pin has a manylinux x86_64 wheel' if r['all_wheels'] else 'missing wheels: ' + ', '.join(r['missing'])}")
    print(f"{len(pins)} pins checked")
    if not any(r["all_wheels"] for r in report["python"].values()):
        sys.exit("no Python version installs from wheels alone")


if __name__ == "__main__":
    if len(sys.argv) != 3:
        sys.exit(__doc__)
    main(sys.argv[1], sys.argv[2])
