import Target
import OddPacking

theorem wishpool_solution : wishpool_target_prop := by
  intro k hk
  refine ⟨3*k-1,?_⟩
  intro n hn G chi crit
  obtain ⟨base,cycle,valid,_,sep⟩ := OddPack.critical_pack hk hn G chi crit
  exact ⟨base,cycle,valid,sep⟩
