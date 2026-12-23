/-!
# InverseFrontier.GameCerts — Pure-Kernel Strategy Certificates for Positional Games

Compact winning-strategy trees (with double-threat leaves for Maker and disjoint-pairing
leaves for Breaker) checked strictly in the Lean 4 kernel with ZERO `native_decide`.
-/

namespace InverseFrontier

/-- Maker winning strategy certificate (checked in pure kernel). -/
inductive MakerCert where
  | win (L : List Nat) : MakerCert
  | play (x : Nat) (sub : MakerCert) : MakerCert
  | doubleThreat (x1 x2 : Nat) (L1 L2 : List Nat) : MakerCert
  | branch (subs : List (Nat × MakerCert)) : MakerCert

/-- Breaker winning strategy certificate (with disjoint-pairing early stop). -/
inductive BreakerCert where
  | pairing (ps : List (Nat × Nat)) : BreakerCert
  | play (x : Nat) (sub : BreakerCert) : BreakerCert
  | branch (subs : List (Nat × BreakerCert)) : BreakerCert

def cert_int3ap_9_bf : BreakerCert :=
  .play 4 (.branch [(0, .play 3 (.pairing [(1, 2), (6, 7), (5, 8)])), (1, .play 3 (.pairing [(0, 2), (6, 7), (5, 8)])), (2, .play 3 (.pairing [(5, 8), (0, 1), (6, 7)])), (3, .play 5 (.pairing [(0, 6), (1, 2), (7, 8)])), (5, .play 3 (.pairing [(6, 7), (2, 8), (0, 1)])), (6, .play 5 (.pairing [(7, 8), (0, 3), (1, 2)])), (7, .play 5 (.pairing [(6, 8), (0, 3), (1, 2)])), (8, .play 3 (.pairing [(2, 5), (6, 7), (0, 1)]))])

def cert_int3ap_10_bf_b0 : MakerCert :=
  .play 3 (.branch [(1, .play 4 (.doubleThreat 2 5 [2, 3, 4] [3, 4, 5])), (2, .play 5 (.doubleThreat 1 4 [1, 3, 5] [3, 4, 5])), (4, .play 1 (.doubleThreat 2 5 [1, 2, 3] [1, 3, 5])), (5, .play 2 (.doubleThreat 1 4 [1, 2, 3] [2, 3, 4])), (6, .play 1 (.doubleThreat 2 5 [1, 2, 3] [1, 3, 5])), (7, .play 1 (.doubleThreat 2 5 [1, 2, 3] [1, 3, 5])), (8, .play 1 (.doubleThreat 2 5 [1, 2, 3] [1, 3, 5])), (9, .play 1 (.doubleThreat 2 5 [1, 2, 3] [1, 3, 5]))])

def cert_int3ap_10_bf_b1 : MakerCert :=
  .play 3 (.branch [(0, .play 4 (.doubleThreat 2 5 [2, 3, 4] [3, 4, 5])), (2, .play 5 (.doubleThreat 4 7 [3, 4, 5] [3, 5, 7])), (4, .play 6 (.doubleThreat 0 9 [0, 3, 6] [3, 6, 9])), (5, .play 6 (.doubleThreat 0 9 [0, 3, 6] [3, 6, 9])), (6, .play 4 (.doubleThreat 2 5 [2, 3, 4] [3, 4, 5])), (7, .play 4 (.doubleThreat 2 5 [2, 3, 4] [3, 4, 5])), (8, .play 4 (.doubleThreat 2 5 [2, 3, 4] [3, 4, 5])), (9, .play 4 (.doubleThreat 2 5 [2, 3, 4] [3, 4, 5]))])

def cert_int3ap_10_bf_b2 : MakerCert :=
  .play 3 (.branch [(0, .play 5 (.doubleThreat 1 4 [1, 3, 5] [3, 4, 5])), (1, .play 5 (.doubleThreat 4 7 [3, 4, 5] [3, 5, 7])), (4, .play 5 (.doubleThreat 1 7 [1, 3, 5] [3, 5, 7])), (5, .play 6 (.doubleThreat 0 9 [0, 3, 6] [3, 6, 9])), (6, .play 5 (.doubleThreat 1 4 [1, 3, 5] [3, 4, 5])), (7, .play 5 (.doubleThreat 1 4 [1, 3, 5] [3, 4, 5])), (8, .play 5 (.doubleThreat 1 4 [1, 3, 5] [3, 4, 5])), (9, .play 5 (.doubleThreat 1 4 [1, 3, 5] [3, 4, 5]))])

def cert_int3ap_10_bf_b3 : MakerCert :=
  .play 4 (.branch [(0, .play 6 (.doubleThreat 2 5 [2, 4, 6] [4, 5, 6])), (1, .play 0 (.doubleThreat 2 8 [0, 2, 4] [0, 4, 8])), (2, .play 6 (.doubleThreat 5 8 [4, 5, 6] [4, 6, 8])), (5, .play 0 (.doubleThreat 2 8 [0, 2, 4] [0, 4, 8])), (6, .play 0 (.doubleThreat 2 8 [0, 2, 4] [0, 4, 8])), (7, .play 0 (.doubleThreat 2 8 [0, 2, 4] [0, 4, 8])), (8, .play 2 (.doubleThreat 0 6 [0, 2, 4] [2, 4, 6])), (9, .play 0 (.doubleThreat 2 8 [0, 2, 4] [0, 4, 8]))])

def cert_int3ap_10_bf_b4 : MakerCert :=
  .play 3 (.branch [(0, .play 1 (.doubleThreat 2 5 [1, 2, 3] [1, 3, 5])), (1, .play 6 (.doubleThreat 0 9 [0, 3, 6] [3, 6, 9])), (2, .play 5 (.doubleThreat 1 7 [1, 3, 5] [3, 5, 7])), (5, .play 6 (.doubleThreat 0 9 [0, 3, 6] [3, 6, 9])), (6, .play 1 (.doubleThreat 2 5 [1, 2, 3] [1, 3, 5])), (7, .play 1 (.doubleThreat 2 5 [1, 2, 3] [1, 3, 5])), (8, .play 1 (.doubleThreat 2 5 [1, 2, 3] [1, 3, 5])), (9, .play 1 (.doubleThreat 2 5 [1, 2, 3] [1, 3, 5]))])

def cert_z7_4ap_mf : MakerCert :=
  .play 0 (.branch [(1, .play 2 (.branch [(3, .play 4 (.doubleThreat 5 6 [0, 2, 4, 5] [0, 2, 4, 6])), (4, .play 3 (.doubleThreat 5 6 [0, 2, 3, 5] [0, 2, 3, 6])), (5, .play 6 (.doubleThreat 3 4 [0, 2, 3, 6] [0, 2, 4, 6])), (6, .play 5 (.doubleThreat 3 4 [0, 2, 3, 5] [0, 2, 4, 5]))])), (2, .play 4 (.branch [(1, .play 6 (.doubleThreat 3 5 [0, 3, 4, 6] [0, 4, 5, 6])), (3, .play 5 (.doubleThreat 1 6 [0, 1, 4, 5] [0, 4, 5, 6])), (5, .play 3 (.doubleThreat 1 6 [0, 1, 3, 4] [0, 3, 4, 6])), (6, .play 1 (.doubleThreat 3 5 [0, 1, 3, 4] [0, 1, 4, 5]))])), (3, .play 6 (.branch [(1, .play 4 (.doubleThreat 2 5 [0, 2, 4, 6] [0, 4, 5, 6])), (2, .play 5 (.doubleThreat 1 4 [0, 1, 5, 6] [0, 4, 5, 6])), (4, .play 1 (.doubleThreat 2 5 [0, 1, 2, 6] [0, 1, 5, 6])), (5, .play 2 (.doubleThreat 1 4 [0, 1, 2, 6] [0, 2, 4, 6]))])), (4, .play 1 (.branch [(2, .play 5 (.doubleThreat 3 6 [0, 1, 3, 5] [0, 1, 5, 6])), (3, .play 6 (.doubleThreat 2 5 [0, 1, 2, 6] [0, 1, 5, 6])), (5, .play 2 (.doubleThreat 3 6 [0, 1, 2, 3] [0, 1, 2, 6])), (6, .play 3 (.doubleThreat 2 5 [0, 1, 2, 3] [0, 1, 3, 5]))])), (5, .play 3 (.branch [(1, .play 6 (.doubleThreat 2 4 [0, 2, 3, 6] [0, 3, 4, 6])), (2, .play 4 (.doubleThreat 1 6 [0, 1, 3, 4] [0, 3, 4, 6])), (4, .play 2 (.doubleThreat 1 6 [0, 1, 2, 3] [0, 2, 3, 6])), (6, .play 1 (.doubleThreat 2 4 [0, 1, 2, 3] [0, 1, 3, 4]))])), (6, .play 5 (.branch [(1, .play 2 (.doubleThreat 3 4 [0, 2, 3, 5] [0, 2, 4, 5])), (2, .play 1 (.doubleThreat 3 4 [0, 1, 3, 5] [0, 1, 4, 5])), (3, .play 4 (.doubleThreat 1 2 [0, 1, 4, 5] [0, 2, 4, 5])), (4, .play 3 (.doubleThreat 1 2 [0, 1, 3, 5] [0, 2, 3, 5]))]))])

def cert_z7_4ap_bf : BreakerCert :=
  .play 0 (.pairing [(1, 2), (3, 5), (4, 6)])

def cert_z8_4ap_bf_b0 : MakerCert :=
  .play 4 (.branch [(1, .play 5 (.branch [(2, .play 6 (.doubleThreat 3 7 [3, 4, 5, 6] [4, 5, 6, 7])), (3, .play 7 (.doubleThreat 2 6 [2, 4, 5, 7] [4, 5, 6, 7])), (6, .play 2 (.doubleThreat 3 7 [2, 3, 4, 5] [2, 4, 5, 7])), (7, .play 3 (.doubleThreat 2 6 [2, 3, 4, 5] [3, 4, 5, 6]))])), (2, .play 6 (.branch [(1, .play 5 (.doubleThreat 3 7 [3, 4, 5, 6] [4, 5, 6, 7])), (3, .play 7 (.doubleThreat 1 5 [1, 4, 6, 7] [4, 5, 6, 7])), (5, .play 1 (.doubleThreat 3 7 [1, 3, 4, 6] [1, 4, 6, 7])), (7, .play 3 (.doubleThreat 1 5 [1, 3, 4, 6] [3, 4, 5, 6]))])), (3, .play 7 (.branch [(1, .play 5 (.doubleThreat 2 6 [2, 4, 5, 7] [4, 5, 6, 7])), (2, .play 6 (.doubleThreat 1 5 [1, 4, 6, 7] [4, 5, 6, 7])), (5, .play 1 (.doubleThreat 2 6 [1, 2, 4, 7] [1, 4, 6, 7])), (6, .play 2 (.doubleThreat 1 5 [1, 2, 4, 7] [2, 4, 5, 7]))])), (5, .play 1 (.branch [(2, .play 6 (.doubleThreat 3 7 [1, 3, 4, 6] [1, 4, 6, 7])), (3, .play 7 (.doubleThreat 2 6 [1, 2, 4, 7] [1, 4, 6, 7])), (6, .play 2 (.doubleThreat 3 7 [1, 2, 3, 4] [1, 2, 4, 7])), (7, .play 3 (.doubleThreat 2 6 [1, 2, 3, 4] [1, 3, 4, 6]))])), (6, .play 2 (.branch [(1, .play 5 (.doubleThreat 3 7 [2, 3, 4, 5] [2, 4, 5, 7])), (3, .play 7 (.doubleThreat 1 5 [1, 2, 4, 7] [2, 4, 5, 7])), (5, .play 1 (.doubleThreat 3 7 [1, 2, 3, 4] [1, 2, 4, 7])), (7, .play 3 (.doubleThreat 1 5 [1, 2, 3, 4] [2, 3, 4, 5]))])), (7, .play 3 (.branch [(1, .play 5 (.doubleThreat 2 6 [2, 3, 4, 5] [3, 4, 5, 6])), (2, .play 6 (.doubleThreat 1 5 [1, 3, 4, 6] [3, 4, 5, 6])), (5, .play 1 (.doubleThreat 2 6 [1, 2, 3, 4] [1, 3, 4, 6])), (6, .play 2 (.doubleThreat 1 5 [1, 2, 3, 4] [2, 3, 4, 5]))]))])

def cert_z9_4ap_bf : BreakerCert :=
  .play 0 (.branch [(1, .play 2 (.pairing [(3, 5), (6, 8), (4, 7)])), (2, .play 1 (.pairing [(3, 7), (6, 8), (4, 5)])), (3, .play 1 (.pairing [(7, 8), (2, 6), (4, 5)])), (4, .play 2 (.pairing [(5, 6), (1, 8), (3, 7)])), (5, .play 1 (.pairing [(6, 7), (3, 4), (2, 8)])), (6, .play 2 (.pairing [(5, 7), (1, 8), (3, 4)])), (7, .play 1 (.pairing [(5, 6), (4, 8), (2, 3)])), (8, .play 1 (.pairing [(5, 6), (3, 7), (2, 4)]))])

def cert_z7_skew4_mf : BreakerCert :=
  .branch [(0, .play 1 (.pairing [(5, 6), (3, 4)])), (1, .play 0 (.pairing [(2, 3), (4, 5)])), (2, .play 0 (.pairing [(1, 3), (4, 6)])), (3, .play 0 (.pairing [(2, 6), (1, 5)])), (4, .play 0 (.pairing [(1, 5), (2, 6)])), (5, .play 0 (.pairing [(1, 3), (4, 6)])), (6, .play 0 (.pairing [(2, 3), (4, 5)]))]

def cert_z8_skew4_mf : BreakerCert :=
  .pairing [(1, 3), (0, 2), (5, 7), (4, 6)]

def cert_z9_skew4_bf_b0 : MakerCert :=
  .play 3 (.branch [(1, .play 4 (.branch [(2, .play 5 (.doubleThreat 7 8 [3, 4, 5, 7] [3, 4, 5, 8])), (5, .play 2 (.doubleThreat 6 7 [2, 3, 4, 6] [2, 3, 4, 7])), (6, .play 2 (.doubleThreat 7 8 [2, 3, 4, 7] [2, 3, 4, 8])), (7, .play 2 (.doubleThreat 6 8 [2, 3, 4, 6] [2, 3, 4, 8])), (8, .play 2 (.doubleThreat 6 7 [2, 3, 4, 6] [2, 3, 4, 7]))])), (2, .play 4 (.branch [(1, .play 5 (.doubleThreat 7 8 [3, 4, 5, 7] [3, 4, 5, 8])), (5, .play 8 (.doubleThreat 1 6 [1, 3, 4, 8] [3, 4, 6, 8])), (6, .play 1 (.doubleThreat 5 8 [1, 3, 4, 5] [1, 3, 4, 8])), (7, .play 1 (.doubleThreat 5 8 [1, 3, 4, 5] [1, 3, 4, 8])), (8, .play 5 (.doubleThreat 1 7 [1, 3, 4, 5] [3, 4, 5, 7]))])), (4, .play 5 (.branch [(1, .play 7 (.doubleThreat 2 6 [2, 3, 5, 7] [3, 5, 6, 7])), (2, .play 6 (.doubleThreat 1 7 [1, 3, 5, 6] [3, 5, 6, 7])), (6, .play 2 (.doubleThreat 1 7 [1, 2, 3, 5] [2, 3, 5, 7])), (7, .play 1 (.doubleThreat 2 6 [1, 2, 3, 5] [1, 3, 5, 6])), (8, .play 1 (.doubleThreat 2 6 [1, 2, 3, 5] [1, 3, 5, 6]))])), (5, .play 1 (.branch [(2, .play 8 (.doubleThreat 4 7 [1, 3, 4, 8] [1, 3, 7, 8])), (4, .play 2 (.doubleThreat 6 7 [1, 2, 3, 6] [1, 2, 3, 7])), (6, .play 2 (.doubleThreat 7 8 [1, 2, 3, 7] [1, 2, 3, 8])), (7, .play 2 (.doubleThreat 6 8 [1, 2, 3, 6] [1, 2, 3, 8])), (8, .play 2 (.doubleThreat 6 7 [1, 2, 3, 6] [1, 2, 3, 7]))])), (6, .play 1 (.branch [(2, .play 4 (.doubleThreat 5 8 [1, 3, 4, 5] [1, 3, 4, 8])), (4, .play 2 (.doubleThreat 5 7 [1, 2, 3, 5] [1, 2, 3, 7])), (5, .play 2 (.doubleThreat 7 8 [1, 2, 3, 7] [1, 2, 3, 8])), (7, .play 2 (.doubleThreat 5 8 [1, 2, 3, 5] [1, 2, 3, 8])), (8, .play 2 (.doubleThreat 5 7 [1, 2, 3, 5] [1, 2, 3, 7]))])), (7, .play 1 (.branch [(2, .play 4 (.doubleThreat 5 8 [1, 3, 4, 5] [1, 3, 4, 8])), (4, .play 2 (.doubleThreat 5 6 [1, 2, 3, 5] [1, 2, 3, 6])), (5, .play 2 (.doubleThreat 6 8 [1, 2, 3, 6] [1, 2, 3, 8])), (6, .play 2 (.doubleThreat 5 8 [1, 2, 3, 5] [1, 2, 3, 8])), (8, .play 2 (.doubleThreat 5 6 [1, 2, 3, 5] [1, 2, 3, 6]))])), (8, .play 1 (.branch [(2, .play 5 (.doubleThreat 4 6 [1, 3, 4, 5] [1, 3, 5, 6])), (4, .play 2 (.doubleThreat 5 6 [1, 2, 3, 5] [1, 2, 3, 6])), (5, .play 2 (.doubleThreat 6 7 [1, 2, 3, 6] [1, 2, 3, 7])), (6, .play 2 (.doubleThreat 5 7 [1, 2, 3, 5] [1, 2, 3, 7])), (7, .play 2 (.doubleThreat 5 6 [1, 2, 3, 5] [1, 2, 3, 6]))]))])

def cert_f3sq_3ap_mf : MakerCert :=
  .play 0 (.branch [(1, .play 2 (.branch [(3, .play 4 (.doubleThreat 6 8 [2, 4, 6] [0, 4, 8])), (4, .play 3 (.doubleThreat 6 7 [0, 3, 6] [2, 3, 7])), (5, .play 3 (.doubleThreat 6 7 [0, 3, 6] [2, 3, 7])), (6, .play 5 (.doubleThreat 7 8 [0, 5, 7] [2, 5, 8])), (7, .play 4 (.doubleThreat 6 8 [2, 4, 6] [0, 4, 8])), (8, .play 3 (.doubleThreat 6 7 [0, 3, 6] [2, 3, 7]))])), (2, .play 1 (.branch [(3, .play 4 (.doubleThreat 7 8 [1, 4, 7] [0, 4, 8])), (4, .play 3 (.doubleThreat 6 8 [0, 3, 6] [1, 3, 8])), (5, .play 3 (.doubleThreat 6 8 [0, 3, 6] [1, 3, 8])), (6, .play 4 (.doubleThreat 7 8 [1, 4, 7] [0, 4, 8])), (7, .play 3 (.doubleThreat 6 8 [0, 3, 6] [1, 3, 8])), (8, .play 5 (.doubleThreat 6 7 [1, 5, 6] [0, 5, 7]))])), (3, .play 1 (.branch [(2, .play 4 (.doubleThreat 7 8 [1, 4, 7] [0, 4, 8])), (4, .play 2 (.win [0, 1, 2])), (5, .play 2 (.win [0, 1, 2])), (6, .play 2 (.win [0, 1, 2])), (7, .play 2 (.win [0, 1, 2])), (8, .play 2 (.win [0, 1, 2]))])), (4, .play 1 (.branch [(2, .play 3 (.doubleThreat 6 8 [0, 3, 6] [1, 3, 8])), (3, .play 2 (.win [0, 1, 2])), (5, .play 2 (.win [0, 1, 2])), (6, .play 2 (.win [0, 1, 2])), (7, .play 2 (.win [0, 1, 2])), (8, .play 2 (.win [0, 1, 2]))])), (5, .play 1 (.branch [(2, .play 3 (.doubleThreat 6 8 [0, 3, 6] [1, 3, 8])), (3, .play 2 (.win [0, 1, 2])), (4, .play 2 (.win [0, 1, 2])), (6, .play 2 (.win [0, 1, 2])), (7, .play 2 (.win [0, 1, 2])), (8, .play 2 (.win [0, 1, 2]))])), (6, .play 1 (.branch [(2, .play 4 (.doubleThreat 7 8 [1, 4, 7] [0, 4, 8])), (3, .play 2 (.win [0, 1, 2])), (4, .play 2 (.win [0, 1, 2])), (5, .play 2 (.win [0, 1, 2])), (7, .play 2 (.win [0, 1, 2])), (8, .play 2 (.win [0, 1, 2]))])), (7, .play 1 (.branch [(2, .play 3 (.doubleThreat 6 8 [0, 3, 6] [1, 3, 8])), (3, .play 2 (.win [0, 1, 2])), (4, .play 2 (.win [0, 1, 2])), (5, .play 2 (.win [0, 1, 2])), (6, .play 2 (.win [0, 1, 2])), (8, .play 2 (.win [0, 1, 2]))])), (8, .play 1 (.branch [(2, .play 5 (.doubleThreat 6 7 [1, 5, 6] [0, 5, 7])), (3, .play 2 (.win [0, 1, 2])), (4, .play 2 (.win [0, 1, 2])), (5, .play 2 (.win [0, 1, 2])), (6, .play 2 (.win [0, 1, 2])), (7, .play 2 (.win [0, 1, 2]))]))])

def cert_f3sq_3ap_bf_b0 : MakerCert :=
  .play 1 (.branch [(2, .play 3 (.branch [(4, .play 8 (.win [1, 3, 8])), (5, .play 8 (.win [1, 3, 8])), (6, .play 8 (.win [1, 3, 8])), (7, .play 8 (.win [1, 3, 8])), (8, .play 4 (.doubleThreat 5 7 [3, 4, 5] [1, 4, 7]))])), (3, .play 4 (.branch [(2, .play 7 (.win [1, 4, 7])), (5, .play 7 (.win [1, 4, 7])), (6, .play 7 (.win [1, 4, 7])), (7, .play 6 (.doubleThreat 2 5 [2, 4, 6] [1, 5, 6])), (8, .play 7 (.win [1, 4, 7]))])), (4, .play 5 (.branch [(2, .play 6 (.win [1, 5, 6])), (3, .play 6 (.win [1, 5, 6])), (6, .play 8 (.doubleThreat 2 3 [2, 5, 8] [1, 3, 8])), (7, .play 6 (.win [1, 5, 6])), (8, .play 6 (.win [1, 5, 6]))])), (5, .play 3 (.branch [(2, .play 8 (.win [1, 3, 8])), (4, .play 8 (.win [1, 3, 8])), (6, .play 8 (.win [1, 3, 8])), (7, .play 8 (.win [1, 3, 8])), (8, .play 7 (.doubleThreat 2 4 [2, 3, 7] [1, 4, 7]))])), (6, .play 3 (.branch [(2, .play 8 (.win [1, 3, 8])), (4, .play 8 (.win [1, 3, 8])), (5, .play 8 (.win [1, 3, 8])), (7, .play 8 (.win [1, 3, 8])), (8, .play 4 (.doubleThreat 5 7 [3, 4, 5] [1, 4, 7]))])), (7, .play 3 (.branch [(2, .play 8 (.win [1, 3, 8])), (4, .play 8 (.win [1, 3, 8])), (5, .play 8 (.win [1, 3, 8])), (6, .play 8 (.win [1, 3, 8])), (8, .play 5 (.doubleThreat 4 6 [3, 4, 5] [1, 5, 6]))])), (8, .play 4 (.branch [(2, .play 7 (.win [1, 4, 7])), (3, .play 7 (.win [1, 4, 7])), (5, .play 7 (.win [1, 4, 7])), (6, .play 7 (.win [1, 4, 7])), (7, .play 5 (.doubleThreat 3 6 [3, 4, 5] [1, 5, 6]))]))])

def cert_z5_3ap_mf : MakerCert :=
  .play 0 (.branch [(1, .play 2 (.doubleThreat 3 4 [0, 2, 3] [0, 2, 4])), (2, .play 1 (.doubleThreat 3 4 [0, 1, 3] [0, 1, 4])), (3, .play 1 (.doubleThreat 2 4 [0, 1, 2] [0, 1, 4])), (4, .play 1 (.doubleThreat 2 3 [0, 1, 2] [0, 1, 3]))])

def cert_z5_3ap_bf : BreakerCert :=
  .play 0 (.pairing [(1, 3), (2, 4)])

def cert_z7_3ap_bf_b0 : MakerCert :=
  .play 1 (.branch [(2, .play 3 (.doubleThreat 5 6 [1, 3, 5] [1, 3, 6])), (3, .play 4 (.doubleThreat 5 6 [1, 4, 5] [1, 4, 6])), (4, .play 2 (.doubleThreat 3 5 [1, 2, 3] [1, 2, 5])), (5, .play 3 (.doubleThreat 2 6 [1, 2, 3] [1, 3, 6])), (6, .play 2 (.doubleThreat 3 5 [1, 2, 3] [1, 2, 5]))])

end InverseFrontier
