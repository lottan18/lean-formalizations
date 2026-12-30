import Early.CoverCertificate

/-! Finite tests for periods in §3, including the two periods 432 and
576 in which the eleven moduli can occur. Every computation in this
file is checked by kernel reduction. -/
namespace Early.Cover

def directPeriods : List ℕ := [11,35,75,63,135,243,100,324,112,432,320,576,768,1024]

def run : ℕ → Machine
  | 6 => (2,3,[(3,1),(0,0),(2,3),(6,1)])
  | 8 => (8,1,[(0,0),(2,1),(0,0),(4,1),(0,0),(8,1)])
  | 11 => (1,11,[(11,1)])
  | 35 => (1,35,[(5,7),(7,5),(35,1)])
  | 75 => (1,75,[(3,25),(5,15),(15,5),(25,3),(75,1)])
  | 63 => (1,63,[(3,21),(7,9),(9,7),(21,3),(63,1)])
  | 135 => (1,135,[(3,45),(5,27),(9,15),(15,9),(27,5),(45,3),(135,1)])
  | 243 => (1,243,[(3,81),(9,27),(27,9),(81,3),(243,1)])
  | 100 => (4,25,[(5,5),(25,1),(0,0),(10,5),(50,1),(0,0),(4,25),(20,5),(100,1)])
  | 324 => (4,81,[(3,27),(9,9),(27,3),(81,1),(0,0),(6,27),(18,9),(54,3),(162,1),(0,0),(4,81),(12,27),(36,9),(108,3),(324,1)])
  | 112 => (16,7,[(7,1),(0,0),(14,1),(0,0),(4,7),(28,1),(0,0),(8,7),(56,1),(0,0),(16,7),(112,1)])
  | 432 => (16,27,[(3,9),(9,3),(27,1),(0,0),(6,9),(18,3),(54,1),(0,0),(4,27),(12,9),(36,3),(108,1),(0,0),(8,27),(24,9),(72,3),(216,1),(0,0),(16,27),(48,9),(144,3),(432,1)])
  | 320 => (64,5,[(5,1),(0,0),(10,1),(0,0),(4,5),(20,1),(0,0),(8,5),(40,1),(0,0),(16,5),(80,1),(0,0),(32,5),(160,1),(0,0),(64,5),(320,1)])
  | 576 => (64,9,[(3,3),(9,1),(0,0),(6,3),(18,1),(0,0),(4,9),(12,3),(36,1),(0,0),(8,9),(24,3),(72,1),(0,0),(16,9),(48,3),(144,1),(0,0),(32,9),(96,3),(288,1),(0,0),(64,9),(192,3),(576,1)])
  | 768 => (256,3,[(3,1),(0,0),(6,1),(0,0),(4,3),(12,1),(0,0),(8,3),(24,1),(0,0),(16,3),(48,1),(0,0),(32,3),(96,1),(0,0),(64,3),(192,1),(0,0),(128,3),(384,1),(0,0),(256,3),(768,1)])
  | 1024 => (1024,1,[(0,0),(0,0),(4,1),(0,0),(8,1),(0,0),(16,1),(0,0),(32,1),(0,0),(64,1),(0,0),(128,1),(0,0),(256,1),(0,0),(512,1),(0,0),(1024,1)])
  | 12 => (4,3,[(3,1),(0,0),(6,1),(0,0),(4,3),(12,1)])
  | 36 => (4,9,[(3,3),(9,1),(0,0),(6,3),(18,1),(0,0),(4,9),(12,3),(36,1)])
  | 48 => (16,3,[(3,1),(0,0),(6,1),(0,0),(4,3),(12,1),(0,0),(8,3),(24,1),(0,0),(16,3),(48,1)])
  | _ => (0,0,[])

set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

theorem direct_certified : directPeriods.all (fun M =>
    (0 < M) && certified M 3 11 eleven (run M)) := by decide +kernel

theorem base_certified : [12,36,48].all (fun M =>
    (0 < M) && certified M 3 11 [] (run M)) := by decide +kernel

theorem four_certified : [6,8].all (fun M =>
    (0 < M) && certified M 2 4 [] (run M)) := by decide +kernel

theorem direct_result {S : System} {M : ℕ} (h : M ∈ directPeriods)
    (hv : Valid S) (hc : Covers S) (hl : high S 3)
    (hd : divides S M) (hs : Distinct S) (hb : S.card ≤ 11) :
    S.card = 11 ∧ ∀ c ∈ S, c.2 ∈ eleven := by
  obtain ⟨hp,ht⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp direct_certified M h)
  exact certificate ht (of_decide_eq_true hp) hv hc hl hd hs hb

theorem base_result {S : System} {M : ℕ} (h : M ∈ [12,36,48])
    (hv : Valid S) (hc : Covers S) (hl : high S 3)
    (hd : divides S M) (hs : Distinct S) (hb : S.card ≤ 11) :
    False := by
  obtain ⟨hp,ht⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp base_certified M h)
  obtain ⟨_,hu⟩ := certificate ht (of_decide_eq_true hp) hv hc hl hd hs hb
  obtain ⟨c,hs,_⟩ := hc 0
  exact List.not_mem_nil (hu c hs)

end Early.Cover
