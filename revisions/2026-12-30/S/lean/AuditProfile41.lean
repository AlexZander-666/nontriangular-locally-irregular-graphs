import Profile41
#check @P29.Profiles.Screen.legal_low
#print axioms P29.Profiles.Screen.legal_low
#check @P29.Profiles.Screen.surviving_two
#print axioms P29.Profiles.Screen.surviving_two
#check @P29.Profiles.Screen.volume
#print axioms P29.Profiles.Screen.volume
#check @P29.Profiles.Screen.survived
#print axioms P29.Profiles.Screen.survived
#check @P29.Profiles.Screen.survived_iff
#print axioms P29.Profiles.Screen.survived_iff
#check @P29.Profiles.Screen.survived_numeric
#print axioms P29.Profiles.Screen.survived_numeric
#check @P29.Profiles.Screen.before_filter
#print axioms P29.Profiles.Screen.before_filter

open P29.Profiles
example : Screen.survived Eight.first 4 2 ∧ Screen.survived Eight.second 4 2 :=
  ⟨(Screen.survived_iff Eight.parameters _).mpr Eight.screened.1,
   (Screen.survived_iff Eight.parameters _).mpr Eight.screened.2⟩

example : ¬ Screen.survived (![1,1,3,1,2,0,0,0] : Fin 8 → ℕ) 4 2 := by
  intro bad
  have h := bad.2.2.1
  exact (by decide +kernel : ¬ Irregular29.weight 8
    (uv (extend (![1,1,3,1,2,0,0,0] : Fin 8 → ℕ)) 4) ≤
    Irregular29.cut 4 2 2 (lv (extend (![1,1,3,1,2,0,0,0] : Fin 8 → ℕ)) 2)) h

#check @P29.Build.Pre.x_bounds
#print axioms P29.Build.Pre.x_bounds
#check @P29.Build.Pre.lo_pos
#print axioms P29.Build.Pre.lo_pos
#check @P29.Build.Pre.span
#print axioms P29.Build.Pre.span
#check @P29.Build.Pre.sums
#print axioms P29.Build.Pre.sums
#check @P29.Build.Pre.range_sum
#print axioms P29.Build.Pre.range_sum
#check @P29.Build.Pre.dom
#print axioms P29.Build.Pre.dom
#check @P29.Build.Pre.cap_ordered
#print axioms P29.Build.Pre.cap_ordered
