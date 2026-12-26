import MedicalHarness.Studies.NJ16
import MedicalHarness.Studies.LSMorePartC

/-! 《灵枢》本次采用的条件释读及《难经》十六难设例。否定证据独立给出。 -/
namespace MedicalHarness.Global.Books.LS.Limits
open MedicalHarness.Studies

/-- 九禁旧表第四、七项在原表中的位置。 -/
theorem cited_guards :
    (LSMore.feverBans.drop 3 |>.take 1).map LSMore.Case.full =
      [["老人或婴儿","热病","热而腹满"]] ∧
    (LSMore.feverBans.drop 6 |>.take 2).map LSMore.Case.full =
      [["汗不出","热病","欬而衄"],["出不至足","热病","欬而衄"]] := by decide

theorem fourth (disease fever full old infant : Prop) :
    disease ∧ (fever ∧ full) ∧ (old ∨ infant) ↔
      (disease ∧ old ∧ fever ∧ full) ∨ (disease ∧ infant ∧ fever ∧ full) := by
  constructor
  · rintro ⟨a,⟨b,c⟩,d|e⟩
    · exact .inl ⟨a,d,b,c⟩
    · exact .inr ⟨a,e,b,c⟩
  · rintro (⟨a,d,b,c⟩|⟨a,e,b,c⟩)
    · exact ⟨a,⟨b,c⟩,.inl d⟩
    · exact ⟨a,⟨b,c⟩,.inr e⟩

def seventh (disease cough bleed dry sweat shortOfFeet : Prop) :=
  disease ∧ cough ∧ bleed ∧ (dry ∨ (sweat ∧ shortOfFeet))

theorem expand_seventh (d c b dry wet shortOfFeet : Prop) :
    seventh d c b dry wet shortOfFeet ↔
    (d ∧ (c ∧ b) ∧ dry) ∨ (d ∧ (c ∧ b) ∧ wet ∧ shortOfFeet) := by
  constructor
  · rintro ⟨a,h,g,w|w⟩
    · exact .inl ⟨a,⟨h,g⟩,w⟩
    · exact .inr ⟨a,⟨h,g⟩,w⟩
  · rintro (⟨a,⟨h,g⟩,w⟩|⟨a,⟨h,g⟩,w⟩)
    · exact ⟨a,h,g,.inl w⟩
    · exact ⟨a,h,g,.inr w⟩

theorem sweat_unknown (d c b shortOfFeet : Prop) :
    ¬ seventh d c b False False shortOfFeet := by simp [seventh]

/-- 不躁与未记躁分开。躁而不散数可区别集注与马注。 -/
def collected (quiet agitated notDispersedRapid : Prop) :=
  quiet ∨ (agitated ∧ notDispersedRapid)

def ma (quiet notDispersed rapid : Prop) := quiet ∧ notDispersed ∧ rapid

theorem readings (separate rapid : Prop) :
    collected False True True ∧ ¬ ma False separate rapid ∧
    ¬ collected False False True := by simp [collected,ma]

/-- 无闻是否统领有脓支，差别恰在已给有脓、未给无闻。 -/
theorem ears (pus dry deaf : Prop) :
    (pus ∨ (dry ∧ deaf)) ∧ ¬ ((pus ∨ dry) ∧ deaf) ↔ pus ∧ ¬ deaf := by
  constructor
  · rintro ⟨h|h,n⟩
    · exact ⟨h,fun d => n ⟨.inl h,d⟩⟩
    · exact (n ⟨.inr h.1,h.2⟩).elim
  · exact fun h => ⟨.inl h.1,fun d => h.2 d.2⟩

/-- 两本同取且把同一对象在同刻同尺度的多、少视作互斥时，才有不相容。 -/
theorem editions (localText parallel same exclusive : Prop) :
    (∃ high low : Prop, (localText → high) ∧ (parallel → low) ∧
      (same → exclusive → ¬ (high ∧ low))) ↔ ¬(localText ∧ parallel ∧ same ∧ exclusive) := by
  constructor
  · rintro ⟨_,_,a,b,c⟩ ⟨x,y,s,e⟩
    exact c s e ⟨a x,b y⟩
  · exact fun h => ⟨localText,parallel,id,id,fun s e p => h ⟨p.1,p.2,s,e⟩⟩

/-- 两例各自给全时两判同存，未加入脏属唯一的前提。 -/
theorem joint_examples (x y : List String) :
    NJ16.verdict x (x ++ y) [] = some true ∧ NJ16.verdict y (x ++ y) [] = some true := by
  have a : x ⊆ x ++ y := fun {_} h => List.mem_append_left y h
  have b : y ⊆ x ++ y := fun {_} h => List.mem_append_right x h
  simp [NJ16.verdict,a,b]

/-- 已有一项明见及一项明否，且证据相容，不能按全有或全无归属。 -/
theorem mixed {pulse x y : String} {signs seen denied : List String}
    (ok : ∀ q ∈ seen, q ∉ denied) (a : x ∈ signs) (b : y ∈ signs)
    (p : x ∈ seen) (n : y ∈ denied) :
    NJ16.verdict (pulse :: signs) seen denied = none := by
  have pos : ¬signs ⊆ seen := fun h => ok _ (h b) n
  have neg : ¬signs ⊆ denied := fun h => ok _ p (h a)
  simp [NJ16.verdict,List.cons_subset,pos,neg]

end MedicalHarness.Global.Books.LS.Limits
