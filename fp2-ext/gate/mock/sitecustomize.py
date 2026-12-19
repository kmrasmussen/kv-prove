"""Pod-readiness gate: on PYTHONPATH of the pod session's processes (never on a pod). Every subprocess whose program is
one of the real GPU prover binaries ($GATE_GPU_PROVERS, colon-separated absolute paths) and that has PROGRAM and PROOF
(three words or more) is started as `python3 -I $GATE_MOCK REAL_BINARY words...` instead. Calls with fewer words
(--version, the usage text) and every other program run unchanged. The pod's own sitecustomize (Ubuntu's) is chained.
"""
import os
import subprocess

_provers = {p for p in os.environ.get("GATE_GPU_PROVERS", "").split(":") if p}
_mock = os.environ.get("GATE_MOCK")
if _provers and _mock:
    _init = subprocess.Popen.__init__

    def _gate_init(self, args, *rest, **kw):
        if isinstance(args, (list, tuple)) and len(args) >= 3:
            cwd = kw.get("cwd") or os.getcwd()
            first = os.fspath(args[0])
            path = os.path.realpath(first if os.path.isabs(first) else os.path.join(os.fspath(cwd), first))
            if path in _provers:
                args = [os.environ.get("GATE_PYTHON", "/usr/bin/python3"), "-I", _mock, path, *map(os.fspath, args[1:])]
        return _init(self, args, *rest, **kw)

    subprocess.Popen.__init__ = _gate_init

try:  # Ubuntu's own sitecustomize, which this file shadows
    import importlib.util as _u
    _spec = _u.spec_from_file_location("_system_sitecustomize", "/usr/lib/python3.12/sitecustomize.py")
    if _spec and os.path.exists(_spec.origin):
        _spec.loader.exec_module(_u.module_from_spec(_spec))
except Exception:
    pass
