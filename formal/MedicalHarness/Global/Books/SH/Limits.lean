import MedicalHarness.Global.Books.SH

/-! 同一观察的多重归属，同次处置的许可和禁令。仅比较固定的本次对象与阶段。
    不将证候集合倒读成确诊条件，也不把“不可”解释成已经没有实施。 -/
namespace MedicalHarness.Global.Books.SH.Limits

variable {C : Type}

/-- positive 和 negative 分别是已获充分证据的归属和排除。没有其余约束时的精确投影。 -/
def fits (positive negative actual : C → Prop) :=
  (∀ c, positive c → actual c) ∧ (∀ c, negative c → ¬ actual c)

theorem classification_iff (positive negative : C → Prop) :
    (∃ actual, fits positive negative actual) ↔ ∀ c, positive c → ¬negative c := by
  constructor
  · exact fun ⟨_,a,b⟩ c pos neg => b c neg (a c pos)
  · exact fun h => ⟨positive,fun _ => id,fun c n p => h c p n⟩

theorem overlap_allowed (cs : List C) :
    ∃ actual, fits (· ∈ cs) (fun _ => False) actual ∧ ∀ c, actual c ↔ c ∈ cs :=
  ⟨(· ∈ cs),⟨fun _ => id,fun _ => False.elim⟩,fun _ => Iff.rfl⟩

/-- 即使另有一位满足提纲的成员，单向关系也不能推出观察齐备就一定入类。 -/
theorem direction_open :
    ∃ member hasSigns : Bool → Prop, (∀ i, member i → hasSigns i) ∧
      member true ∧ hasSigns false ∧ ¬member false :=
  ⟨(· = true),fun _ => True,fun _ _ => trivial,rfl,trivial,by decide⟩

/-- 同类正反结论已各自触发时，观察编号是否相同决定其能否并存。 -/
theorem aligned_signs (x y : C) :
    (∃ member : C → Prop, member x ∧ ¬member y) ↔ x ≠ y := by
  exact ⟨fun ⟨_,a,b⟩ h => b (h ▸ a), fun h => ⟨(· = x),rfl,Ne.symm h⟩⟩

/-- 第123条，前六候齐，若不尔按未曾极吐下。
    给齐末段三候后，可另问是否同一病史、是否接受由呕推史、是否独立开出末方。 -/
def historyFits (same infer prescribe : Prop) :=
  ∃ past previous giveFirst giveSecond : Prop,
    ¬past ∧ ¬giveFirst ∧ (infer → previous) ∧ (prescribe → giveSecond) ∧
    (same → (past ↔ previous) ∧ (giveFirst ↔ giveSecond))

theorem history_iff (same infer prescribe : Prop) :
    historyFits same infer prescribe ↔ ¬(same ∧ (infer ∨ prescribe)) := by
  constructor
  · rintro ⟨_,_,_,_,no,ban,ip,give,join⟩ ⟨s,i|p⟩
    · exact no ((join s).1.mpr (ip i))
    · exact ban ((join s).2.mpr (give p))
  · intro h
    exact ⟨False,infer,False,prescribe,id,id,id,id,fun s =>
      ⟨⟨False.elim,fun i => h ⟨s,.inl i⟩⟩,⟨False.elim,fun p => h ⟨s,.inr p⟩⟩⟩⟩

/-- 分开对齐病史、对齐用方的两个要求。任一个矛盾见证都不需要另一个。 -/
theorem split_iff (sameHistory sameDecision infer prescribe : Prop) :
    (∃ past previous giveFirst giveSecond : Prop, ¬past ∧ ¬giveFirst ∧
      (infer → previous) ∧ (prescribe → giveSecond) ∧
      (sameHistory → (past ↔ previous)) ∧ (sameDecision → (giveFirst ↔ giveSecond))) ↔
    ¬(sameHistory ∧ infer) ∧ ¬(sameDecision ∧ prescribe) := by
  constructor
  · rintro ⟨_,_,_,_,no,ban,ip,give,h,d⟩
    exact ⟨fun ⟨s,i⟩ => no ((h s).mpr (ip i)),fun ⟨s,p⟩ => ban ((d s).mpr (give p))⟩
  · rintro ⟨a,b⟩
    exact ⟨False,infer,False,prescribe,id,id,id,id,
      fun s => ⟨False.elim,fun i => a ⟨s,i⟩⟩,fun s => ⟨False.elim,fun p => b ⟨s,p⟩⟩⟩

/-- 164条。表未解和表解若绑在同一观察，则前提已相斥。
    按前后两个时点可同一病程先禁止后许可。 -/
theorem exterior :
    (∃ clear permit : Nat → Prop,
      ¬clear 0 ∧ clear 1 ∧ (∀ t, ¬clear t → ¬permit t) ∧ (∀ t, clear t → permit t)) ∧
    (∀ clear : Nat → Prop, ∀ t, ¬ (¬clear t ∧ clear t)) :=
  ⟨⟨(· = 1),(· = 1),by decide,rfl,fun _ => id,fun _ => id⟩,fun _ _ h => h.1 h.2⟩

/-- 第209、214条：试后才比较正反证据。未知容两种补全，不从一次试后推出下一次结果。 -/
theorem trial (tried : Bool) (obs : Option Bool) :
    (MedicalHarness.Studies.SH08C.permit tried obs = some false ↔ tried ∧ obs = some false) ∧
    (obs = none → Completes obs true ∧ Completes obs false) ∧
    ¬(obs = some true ∧ obs = some false) := by
  cases tried <;> simp [MedicalHarness.Studies.SH08C.permit,completes_iff] <;> grind

/-- 同一处置比较。一般指征只有再加上可转为本次许可，才与本次禁令对立。 -/
theorem simultaneous (general blocked transfer : Prop) :
    (∃ allowed : Prop, (general → transfer → allowed) ∧ (blocked → ¬allowed)) ↔
    ¬(general ∧ blocked ∧ transfer) :=
  ⟨fun ⟨_,p,n⟩ ⟨g,b,t⟩ => n b (p g t),
   fun h => ⟨general ∧ transfer,And.intro,fun b ⟨g,t⟩ => h ⟨g,b,t⟩⟩⟩

/-- 第372条与金匮17.36。温里建议不推出已经温里，也不推出里已和。 -/
theorem sequence_open :
    (∃ advised performed follow : Prop, advised ∧ ¬performed ∧ ¬follow ∧ (performed → follow)) ∧
    (∃ advised performed follow settled : Prop,
      advised ∧ performed ∧ follow ∧ ¬settled ∧ (performed → follow)) :=
  ⟨⟨True,False,False,trivial,id,id,id⟩,⟨True,True,True,False,trivial,trivial,trivial,id,id⟩⟩

end MedicalHarness.Global.Books.SH.Limits
