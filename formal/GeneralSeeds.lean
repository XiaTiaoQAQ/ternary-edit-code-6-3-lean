import SeedFacts

namespace TernaryEdit35

theorem seed_checked_general (b n : Nat) (distinct : (pinsFor b).Nodup) (size : (pinsFor b).length=n)
    (small : n≤35) (upper : AtMost row6 (afterPicks row6 (pinsFor b) (fullMask 6)) (35-n)) :
    SeedBound b := by
  intro C hc hfix
  obtain ⟨hp,hin⟩ := smaller_graph_packing graph6_valid hc
  have hh := pinned_bound (pinsFor b) hp hin distinct hfix upper
  rw [size] at hh
  simpa only [List.length_map, Nat.sub_add_cancel small] using hh

end TernaryEdit35
