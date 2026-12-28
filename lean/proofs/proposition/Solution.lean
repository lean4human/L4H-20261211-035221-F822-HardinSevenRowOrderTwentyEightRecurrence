-- trureturing-ref: 5a7ca257b9e2907b107478209e5a5c1c0c282ca5
import Target
import Staged370
import Normalization

open Hardin
theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨answer,last,solve finiteTree (fun k => Nat.card (Literal k)) ?_⟩
  intro k hk
  rw [Nat.card_congr (litEquiv hk)]
  exact normCount hk
