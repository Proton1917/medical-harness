import MedicalHarness.Studies.SW01
import MedicalHarness.Studies.JG22

namespace MedicalHarness.Unified.Population
open MedicalHarness.Studies

/-- 四个位置依次为乳牙月、换齿岁、第二阶段岁、真牙岁。位置不互换。 -/
abbrev Schedule := Nat × Nat × Nat × Nat

def schedule (k : Nat) : Schedule := (k, k, 2*k, 3*k)

/-- 《温病条辨》卷六的明列年龄。第二阶段只对齐岁数。 -/
theorem namedSchedules :
    schedule 7 = (7, 7, 14, 21) ∧ schedule 8 = (8, 8, 16, 24) := by decide

/-- 以换齿岁数校准，所有允许解释在其余三个位置上都相同。 -/
theorem identify (a b : Nat) :
    (schedule a).2.1 = (schedule b).2.1 ↔ schedule a = schedule b := by
  constructor
  · intro h
    change a = b at h
    rw [h]
  · intro h
    rw [h]

theorem noSingleCalendar :
    ¬ ∃ k, (schedule k).2.1 = 7 ∧ (schedule k).2.1 = 8 := by
  rintro ⟨_, h, g⟩
  exact (by decide : (7 : Nat) ≠ 8) (h.symm.trans g)

/-- 若同时保留女、男两组原读，不能任取一组的岁数填入另一组。 -/
theorem originalAges :
    (⟨.event, "天癸至"⟩ : SWCore.Fact) ∈ SWCore.run SW01.rules
      [⟨.group, "女子"⟩, ⟨.time, "十四岁"⟩] ∧
    (⟨.event, "天癸至"⟩ : SWCore.Fact) ∈ SWCore.run SW01.rules
      [⟨.group, "丈夫"⟩, ⟨.time, "十六岁"⟩] ∧
    (⟨.event, "天癸至"⟩ : SWCore.Fact) ∉ SWCore.run SW01.rules
      [⟨.group, "丈夫"⟩, ⟨.time, "十四岁"⟩] := by decide

/-- 原有两表分别推断，不把病理性经断与无子互转。 -/
theorem historyMatters :
    (⟨.absence, "有子"⟩ : SWCore.Fact) ∉ SWCore.run SW01.rules
      [⟨.group, "女子"⟩, ⟨.time, "四十九岁"⟩] ∧
    (⟨.absence, "有子"⟩ : SWCore.Fact) ∈ SWCore.run SW01.rules
      [⟨.group, "女子"⟩, ⟨.time, "四十九岁"⟩, ⟨.context, "任脉虚太冲脉衰少"⟩,
       ⟨.context, "天癸竭地道不通"⟩] ∧
    "经水断绝" ∈ JGReason.outcomes JG22.branches ["虚","积冷","结气"] ∧
    "带下，温经汤" ∉ JGReason.outcomes JG22.branches ["年五十所"] ∧
    "带下，温经汤" ∈ JGReason.outcomes JG22.branches
      ["年五十所","下利数十日","暮发热","少腹里急","腹满","手掌烦热","唇口干燥","曾经半产"] := by
  decide

/-- 同一事件的日数容许落在闭区间内，另有严格的先后要求。 -/
theorem overlap (lo hi after : Nat) :
    (∃ day, lo ≤ day ∧ day ≤ hi ∧ after < day) ↔ lo ≤ hi ∧ after < hi := by
  constructor
  · rintro ⟨_, h, g, f⟩
    exact ⟨Nat.le_trans h g, Nat.lt_of_lt_of_le f g⟩
  · exact fun h => ⟨hi, h.1, Nat.le_refl _, h.2⟩

/-- 月份上界乘以月长上界。即使把八月龄放宽到未满九月也无解。 -/
theorem firstToothConflict {months cap wu qian : Nat}
    (month : months ≤ 9) (length : cap ≤ 31)
    (early : wu ≤ months * cap) (late : 320 < qian) (same : wu = qian) : False := by
  have h := Nat.le_trans early (Nat.mul_le_mul month length)
  omega

/-- 对更宽的界限试验。按每月最多三十一日，最早可能相容的上界是十一月。 -/
theorem monthThreshold (months : Nat) :
    (∃ d, 1 ≤ d ∧ d ≤ months * 31 ∧ 320 < d) ↔ 11 ≤ months := by
  rw [overlap]
  omega

/-- 四项分别开关，固定月长界。每撤一项可满足，且覆盖全部开关组合。 -/
def Fits (w q link conversion : Prop) : Prop :=
  ∃ m u v : Nat, (w → m = 7 ∨ m = 8) ∧ (q → 320 < v) ∧
    (link → u = v) ∧ (conversion → 1 ≤ u ∧ u ≤ (m+1)*31)

theorem exactCore (w q link conversion : Prop) :
    Fits w q link conversion ↔ ¬(w ∧ q ∧ link ∧ conversion) := by
  constructor
  · rintro ⟨m,u,v,a,b,c,d⟩ ⟨hw,hq,hl,hc⟩
    have hm := a hw
    exact firstToothConflict (by show m+1 ≤ 9; omega) (Nat.le_refl 31)
      (d hc).2 (b hq) (c hl)
  · intro h
    by_cases a : w
    · by_cases b : q
      · by_cases c : link
        · exact ⟨7,321,321,by simp,by simp,fun _ => rfl,
            fun d => (h ⟨a,b,c,d⟩).elim⟩
        · exact ⟨7,210,321,by simp,by simp,fun e => (c e).elim,by simp⟩
      · exact ⟨7,210,210,by simp,fun e => (b e).elim,fun _ => rfl,by simp⟩
    · exact ⟨11,321,321,fun e => (a e).elim,by simp,fun _ => rfl,by simp⟩

/-- 《傅青主女科》十九，外观与作者所断之间的反例。 -/
def FuReport (appears actual : Prop) := appears ∧ ¬actual

theorem apparentIsInsufficient :
    FuReport True False ∧
    ¬ (∀ a t : Prop, FuReport a t → (a → t)) :=
  ⟨⟨trivial, id⟩, fun h => h True False ⟨trivial, id⟩ trivial⟩

/-- 舍去乳牙月龄后，恢复原表的前三期。 -/
theorem originalStages (k : Nat) :
    [(schedule k).2.1, (schedule k).2.2.1, (schedule k).2.2.2] = SW01.ages k 3 := by
  simp [SW01.ages, schedule, List.range_succ]

/-- 同一日差上限能否让两组都与十变后的明文相容。只测试上界放宽。 -/
def sharedMargin (extra : Nat) :=
  ∀ k : Nat, k = 7 ∨ k = 8 → ∃ day : Nat, 1 ≤ day ∧ day ≤ (k+1)*31 + extra ∧ 320 < day

theorem marginExact (extra : Nat) : sharedMargin extra ↔ 73 ≤ extra := by
  constructor
  · intro h
    obtain ⟨d, _, up, lo⟩ := h 7 (.inl rfl)
    omega
  · intro h k hk
    refine ⟨321, by decide, ?_, by decide⟩
    omega

end MedicalHarness.Unified.Population
