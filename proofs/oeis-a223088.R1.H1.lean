import OMAReductions.R_oeis_a223088_R1

open OMA.S_oeis_a223088

private theorem all_ne_82 : (List.range' 2 299).all (fun n => a n != a 1) = true := by
  set_option maxRecDepth 8192 in
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a223088_R1.H1 := by
  intro n hn300 hn2
  have hm : n ∈ List.range' 2 299 := List.mem_range'.mpr ⟨n - 2, by omega, by omega⟩
  have hok := (List.all_eq_true.mp all_ne_82) n hm
  simpa using hok
