import MedicalHarness.Unified.Measurement
import MedicalHarness.Unified.Core
import MedicalHarness.Unified.Validation
import MedicalHarness.Studies.LS42
import MedicalHarness.Studies.SW12

namespace MedicalHarness.Unified.Constitution
open MedicalHarness.Studies

/-- 《异法方宜论》原表的两种不同量词位置。 -/
theorem regionalTable :
    (⟨.sign, "痈疡"⟩ : SWCore.Fact) ∈ SWCore.run SW12.rules
      [⟨.direction, "东方"⟩, ⟨.context, "滨水食鱼嗜咸"⟩] ∧
    (⟨.sign, "痈疡"⟩ : SWCore.Fact) ∉ SWCore.run SW12.rules [⟨.direction, "东方"⟩] ∧
    (⟨.expected, "多痿厥寒热"⟩ : SWCore.Fact) ∈ SWCore.run SW12.rules
      [⟨.direction, "中央"⟩, ⟨.context, "地平湿食杂不劳"⟩] := by decide

/-- 只有在同一人的同一部位、相同观察层次下才合并两路证据。
l 是直接所见，c 是粗理，n 是皮不致密，m 是肉不坚。 -/
def Valid (l c n m loose wind bi : Prop) :=
  (l → loose) ∧ (c ∧ n → loose) ∧ LS42.Tendency loose c m wind bi

theorem least (l c n m : Prop) :
    Valid l c n m (l ∨ c ∧ n) (m ∧ (l ∨ c ∧ n)) (c ∧ m) :=
  ⟨Or.inl, Or.inr, id, id⟩

/-- 给出所有模型都强制的联合判断，不把单向关系反转。 -/
theorem forcedPair (l c n m : Prop) :
    (∀ loose wind bi, Valid l c n m loose wind bi → wind ∧ bi) ↔
      m ∧ c ∧ (l ∨ n) := by
  constructor
  · intro h
    obtain ⟨⟨hm,hl⟩,hc,_⟩ := h _ _ _ (least l c n m)
    exact ⟨hm,hc,hl.imp id And.right⟩
  · rintro ⟨hm,hc,hl⟩ _ _ _ ⟨a,b,w,t⟩
    exact ⟨w ⟨hm,hl.elim a (fun hn => b ⟨hc,hn⟩)⟩,t ⟨hc,hm⟩⟩

/-- 一时开而汗出不等于常态疏理。两种情况下天气、衣着、开、汗出都相同。 -/
def Heat (hot thick opened sweat : Prop) := hot ∧ thick → opened ∧ sweat

theorem openNotLoose :
    Heat True True True True ∧
    Valid False False False True False False False ∧
    Valid True False False True True True False := by
  simp [Heat, Valid, LS42.Tendency]

/-- 在肉不坚层内，m 为总人数，a 为直接疏理，b 为粗理，c 为粗理兼皮不致密。
按后者、其余粗理、其余三行分别记录直接疏理的人数 y、x、z。 -/
def Cells (m a b c x y z : Nat) :=
  c ≤ b ∧ b ≤ m ∧ y ≤ c ∧ x + c ≤ b ∧ z + b ≤ m ∧ x + y + z = a

def Possible (m a b c d : Nat) :=
  ∃ x y z, Cells m a b c x y z ∧ d = c + x

/-- 已由粗理兼皮不致密入选的 c 人单计。其余 b−c 人与 a 人的交叉格是 d−c。 -/
theorem sharpBounds (m a b c d : Nat) :
    Possible m a b c d ↔
    c ≤ b ∧ b ≤ m ∧ a ≤ m ∧ max c (a+b-m) ≤ d ∧ d ≤ min b (a+c) := by
  have four : Global.ExactProjection
      (fun n => c ≤ b ∧ b ≤ m ∧ c ≤ n ∧ Validation.joint m a (b-c) (n-c))
      (fun (x,y,z) => Cells m a b c x y z) (fun t => c+t.1) := by
    apply Core.projection
    · rintro ⟨x,y,z⟩ ⟨h,k,_,_,_,_⟩
      dsimp only
      exact ⟨h,k,by omega,y+z,b-c-x,m-b+c-(y+z),by omega⟩
    · rintro n ⟨_,_,_,u,v,w,_,_,_⟩
      exact ⟨(n-c,min c u,u-c),by simp only [Cells]; omega⟩
  have values := four d
  simp only [Prod.exists,Validation.joint_iff] at values
  rw [show Possible m a b c d ↔ _ by simpa only [Possible,eq_comm] using values.symm]
  omega

theorem identifiable (m a b c : Nat) (hab : a ≤ m) (hbc : c ≤ b) (hbm : b ≤ m) :
    (∀ d e, Possible m a b c d → Possible m a b c e → d = e) ↔
      max c (a+b-m) = min b (a+c) := by
  constructor
  · intro h
    apply h <;> rw [sharpBounds] <;> omega
  · intro h d e hd he
    rw [sharpBounds] at hd he
    omega

/-- 当边际不能唯一确定重叠时，一个交叉格已足够。 -/
theorem oneCell (m a b c x y z x' y' z' : Nat)
    (_left : Cells m a b c x y z) (_right : Cells m a b c x' y' z') :
    c+x = c+x' ↔ x = x' := Nat.add_left_cancel_iff

/-- 同一边际、同一直接疏理与粗理交集，交集中的证据来源不同。 -/
theorem wrongCell :
    Cells 3 1 2 1 0 1 0 ∧ Cells 3 1 2 1 1 0 0 ∧
    0+1 = 1+0 ∧ (1:Nat)+0 ≠ 1+1 := by unfold Cells; decide

/-- 《格致余论》郑案。诊时所见与作者所断之本脉不能由同一真值代替。 -/
def Zheng (seen baseline : Prop) := seen ∧ ¬ baseline

theorem pulseLayers :
    Zheng True False ∧ ¬ ∃ p, Zheng p p :=
  ⟨⟨trivial,id⟩,fun ⟨_,h,g⟩ => g h⟩

/-- 地域、习食、时令、衣着切出的互斥层。一个观察单位只分入一层。 -/
structure Stratum where
  m : Nat
  a : Nat
  b : Nat
  c : Nat
  ha : a ≤ m
  hb : b ≤ m
  hc : c ≤ b

open Measurement (Band inside totalBand)

def interval (s : Stratum) : Band :=
  let low := max s.c (s.a+s.b-s.m)
  (low, min s.b (s.a+s.c) - low)

theorem inInterval (s : Stratum) (n : Nat) :
    inside (interval s) n ↔ Possible s.m s.a s.b s.c n := by
  rw [sharpBounds]
  have := s.ha
  have := s.hb
  have := s.hc
  simp only [inside,interval]
  omega

/-- 逐层构造同人交叉表，再合计。 -/
def joint : List Stratum → Nat → Prop
  | [], n => n = 0
  | s::ss, n => ∃ x y, Possible s.m s.a s.b s.c x ∧ joint ss y ∧ x+y = n

theorem stratified (ss : List Stratum) (n : Nat) :
    inside (totalBand (ss.map interval)) n ↔ joint ss n := by
  induction ss generalizing n with
  | nil => simp [inside,totalBand,joint]
  | cons s ss ih =>
    change inside (Measurement.combine (interval s) (totalBand (ss.map interval))) n ↔ _
    simp only [Measurement.split_iff, inInterval, ih, joint]

/-- 两层各有一人，分别只有直接疏理、只有粗理。合池后竟容许两者同见。 -/
theorem poolingLoss :
    Possible 2 1 1 0 1 ∧
    ¬ ∃ d e, Possible 1 1 0 0 d ∧ Possible 1 0 1 0 e ∧ d+e = 1 := by
  simp only [sharpBounds]
  omega

/-- 如果不采纳粗理兼皮不致密通向疏理，保留两个旧条件即可分离两种倾向。 -/
theorem bridgeMatters :
    LS42.Tendency False True True False True ∧
    ¬ Valid False True True True False False True := by
  simp [Valid,LS42.Tendency]

/-- 暑热厚衣与热饮食后汗出可同见，后者单独不提供外伤风。 -/
def Leak (hotMeal sweat externalWind opened named : Prop) :=
  hotMeal ∧ sweat ∧ externalWind ∧ opened → named

theorem sweatNotEnough :
    Heat True True True True ∧ Leak True True False True False ∧
    Leak True True True True True ∧ ¬ Leak True True True True False := by
  simp [Heat,Leak]

end MedicalHarness.Unified.Constitution
