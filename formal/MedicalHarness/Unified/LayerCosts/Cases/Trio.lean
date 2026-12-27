import MedicalHarness.Unified.LayerCosts.Cases.TrioExtra

/-! 从同一份候选取出至少十四条。补证即使已经在旧账内，也只能落入所列
    十二个位置。故不必按候选的具体重合情况重复分支。 -/
namespace MedicalHarness.Unified.LayerCosts.Trio
open Global Global.Joint Irredundance Irredundance.Factor SupportPath Scope Scope.Finite

variable {T : Type} {rs kept : List (Clause Int T)} {hidden : Val T → Prop}

private theorem plain_pay {r : Clause Int T} {s : Arm} (p : Pays source rs s.range r) :
    Pays source rs (plain s).range r := by
  obtain ⟨z,g,k,_⟩ := p.output
  exact ⟨p.mem,p.valid,p.on,p.inputs,⟨z,g,k,by simp [plain,Arm.range]⟩,p.required,p.entails⟩

private theorem distinct {r t : Clause Int T}
    (p : Pays source rs strong.range r) (q : Pays source rs direct.range t) : t ≠ r := by
  rintro rfl
  obtain ⟨x,h,need⟩ := q.required (val [36008]) List.mem_cons_self
  have eq : x = 36008 := List.mem_singleton.mp h
  subst x
  exact (by decide +kernel : (36008 : Int) ∉ K) (p.inputs _ need)

theorem entry (e : Exact rs source Replay.consistent hidden) (pick : Nat → Clause Int T)
    (limit : Link.Limited rs kept pick (refined.map Arm.range) menu) :
    Link.Entry rs kept 0 2 := by
  obtain ⟨xs,nd,length,use⟩ := paths e
  obtain ⟨r,p,ne⟩ := another e (pick 28065)
  obtain ⟨t,q,no⟩ := anotherDirect e
  let actual := t :: r :: xs
  have good : actual.Nodup := by
    refine List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨fun m => noStrong p (use r m),nd⟩⟩
    intro h
    exact (List.mem_cons.mp h).elim (distinct p q) (fun m => no (use _ m))
  have cover : ∀ j ∈ actual, ∃ s ∈ refined, Pays source rs s.range j := by
    intro j hj
    rcases List.mem_cons.mp hj with h|h
    · subst j
      exact ⟨direct,by simp [refined],q⟩
    rcases List.mem_cons.mp h with h|h
    · subst j
      exact ⟨strong,by simp [refined],p⟩
    rcases routed (use j h) with h|h|h
    · exact ⟨a,by simp [refined],h⟩
    · exact ⟨b,by simp [refined],h⟩
    · exact ⟨c,by simp [refined],h⟩
  refine ⟨⟨Link.ranges 0,actual,quota.map pick,2⟩,⟨good,?_,?_,?_⟩,rfl,rfl⟩
  · intro j hj
    obtain ⟨s,sm,k⟩ := cover j hj
    refine ⟨(plain s).range,?_,plain_pay k⟩
    exact List.mem_map.mpr ⟨plain s,show plain s ∈ refined.map plain from
      List.mem_map.mpr ⟨s,sm,rfl⟩,rfl⟩
  · intro j hj prior
    apply List.mem_map.mpr
    rcases List.mem_cons.mp hj with h|h
    · subst j
      obtain ⟨k,hk,eq⟩ := limit 4 t prior direct.range rfl q
      refine ⟨k,?_,eq⟩
      change k ∈ [25235,25382] at hk
      exact (by decide +kernel : ∀ k ∈ [25235,25382], k ∈ quota) k hk
    rcases List.mem_cons.mp h with h|h
    · subst j
      obtain ⟨k,hk,eq⟩ := limit 3 r prior strong.range rfl p
      change k ∈ [28065,28066] at hk
      simp at hk
      rcases hk with rfl|rfl
      · exact (ne eq.symm).elim
      · exact ⟨28066,by decide +kernel,eq⟩
    rcases routed (use j h) with h|h|h
    · exact limit 0 j prior a.range rfl h
    · exact limit 1 j prior b.range rfl h
    · exact limit 2 j prior c.range rfl h
  · change 2 + (quota.map pick).length ≤ (t :: r :: xs).length
    rw [List.length_map,show quota.length = 12 by rfl,List.length_cons,List.length_cons]
    omega

end MedicalHarness.Unified.LayerCosts.Trio
