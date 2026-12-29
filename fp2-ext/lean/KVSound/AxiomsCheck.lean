import KVSound.MultiStack
import KVSound.MultiTurnKV
import KVSound.MultiTurnComplete
import KVSound.MultiTurnZK
import KVSound.MultiTurnZKSim

-- Soundness headline theorems
#print axioms KVSound.gameN
#print axioms KVSound.MultiStackProtocol.compile_sound
#print axioms KVSound.MultiStackProtocol.stack_binds
#print axioms KVSound.multiTurn_kv_agree
#print axioms KVSound.turnRunFromCache_eq_of_agree
#print axioms KVSound.KVSession.committed_under_unique
#print axioms KVSound.KVSession.multiTurn_sound
#print axioms KVSound.fullRunSatisfies_greedy

-- Completeness headline theorems
#print axioms KVSound.prob_false_le_of_searchesFind
#print axioms KVSound.committed_release_check
#print axioms KVSound.MultiStackProtocol.complete_whereFound
#print axioms KVSound.MultiStackProtocol.complete_under_endRule
#print axioms KVSound.MultiStackProtocol.complete_rom
#print axioms KVSound.honestKVBlocks_export_eq
#print axioms KVSound.honestKVBlocks_evalTurn_eq_fullRun
#print axioms KVSound.honest_turnStepClaim_iff_fullRun
#print axioms KVSound.KVSession.multiTurn_complete_whereFound
#print axioms KVSound.KVSession.multiTurn_complete_under_endRule
#print axioms KVSound.KVSession.multiTurn_complete_rom

-- Zero-Knowledge / Hiding headline theorems
#print axioms KVSound.sd_lrealK_idealF
#print axioms KVSound.leafSaltKey_input
#print axioms KVSound.refToIdx_inj_across_turns
#print axioms KVSound.simSessionExp_consistent
#print axioms KVSound.prob_realSessionROA_eq_lrealK
#print axioms KVSound.wfs_realSessionG
#print axioms KVSound.opensOnce_realSessionG
#print axioms KVSound.multiTurn_rom_zk
#print axioms KVSound.multiTurn_rom_indistinguishable

-- Zero-Knowledge with a restricted (secret-independent) simulator
#print axioms KVSound.KVScheme.multiTurn_rom_zk_restricted
#print axioms KVSound.KVScheme.exists_restricted_sim
#print axioms KVSound.KVScheme.multiTurn_rom_indistinguishable_restricted
#print axioms KVSound.Toy.turnHVZK
#print axioms KVSound.Toy.hides_model
