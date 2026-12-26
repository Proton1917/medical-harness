import MedicalHarness.Global.Books.WB

/-! 《温病条辨》在同一病程内比较始病、现时可有多处、传后另有时点。
    自然数只作先后序号，0 是病初，不是日数。不同病类可同属一个人，
    未把脏腑所在、邪气来路、病种三者互作定义。 -/
namespace MedicalHarness.Global.Books.WB.Stages

structure History where
  warm : Prop
  cold : Prop
  initial : String → Prop
  region : Nat → String → Prop
  untreated : Nat → String → Prop
  urgent : Nat → Prop
  lungReverse : Nat → Prop

def moves (h : History) (a b : String) :=
  ∀ t, h.region t a → h.untreated t a → ∃ u, t < u ∧ h.region u b

def theory (h : History) :=
  (h.warm → h.initial "手太阴" ∧ h.region 0 "上焦") ∧
  (h.cold → h.initial "足太阳") ∧
  moves h "上焦" "中焦" ∧ moves h "中焦" "下焦" ∧
  (∀ t, h.urgent t → h.region t "上焦" ∧ h.region t "中焦") ∧
  (∀ t, h.lungReverse t → ∃ u, t < u ∧ h.region u "心包")

/-- 明说不治只限相应阶段。如果在传到中焦时仍不治，才接续第二个箭头。 -/
theorem sequential {h : History} (ok : theory h) (warm : h.warm)
    (untreated : h.untreated 0 "上焦")
    (continued : ∀ u, 0 < u → h.region u "中焦" → h.untreated u "中焦") :
    ∃ u v, 0 < u ∧ u < v ∧ h.region u "中焦" ∧ h.region v "下焦" := by
  obtain ⟨u,a,m⟩ := ok.2.2.1 0 (ok.1 warm).2 untreated
  obtain ⟨v,b,l⟩ := ok.2.2.2.1 u m (continued u a m)
  exact ⟨u,v,a,b,m,l⟩

/-- 例中初受、上焦未清已入中焦、后来下焦分属三个观察序位。下焦和心包是
    两种传后见证，不以心包当下焦。病例编号均未进入判断。 -/
def course (alsoCold : Prop) : History where
  warm := True
  cold := alsoCold
  initial a := a = "手太阴" ∨ (alsoCold ∧ a = "足太阳")
  region t a := (a = "上焦" ∧ t ≤ 1) ∨ (a = "中焦" ∧ t = 1) ∨
    (a = "下焦" ∧ t = 2) ∨ (a = "心包" ∧ t = 3)
  untreated t a := (a = "上焦" ∧ t = 0) ∨ (a = "中焦" ∧ t = 1)
  urgent t := t = 1
  lungReverse t := t = 0

theorem compatible (alsoCold : Prop) : theory (course alsoCold) := by
  refine ⟨fun _ => ⟨.inl rfl,.inl ⟨rfl,by decide⟩⟩,fun c => .inr ⟨c,rfl⟩,?_,?_,?_,?_⟩
  · intro t _ u
    have ht : t = 0 := by simpa [course] using u
    exact ⟨1,by omega,.inr (.inl ⟨rfl,rfl⟩)⟩
  · intro t _ u
    have ht : t = 1 := by simpa [course] using u
    exact ⟨2,by omega,.inr (.inr (.inl ⟨rfl,rfl⟩))⟩
  · intro t e
    change t = 1 at e
    subst t
    exact ⟨.inl ⟨rfl,by decide⟩,.inr (.inl ⟨rfl,rfl⟩)⟩
  · intro t e
    change t = 0 at e
    exact ⟨3,by omega,.inr (.inr (.inr ⟨rfl,rfl⟩))⟩

theorem no_single_region {h : History} (ok : theory h) {t} (both : h.urgent t)
    (single : ∀ a b, h.region t a → h.region t b → a = b) : False :=
  let e := ok.2.2.2.2.1 t both
  (by decide : "上焦" ≠ "中焦") (single _ _ e.1 e.2)

theorem stages_live :
    theory (course False) ∧ (course False).urgent 1 ∧
    (course False).region 2 "下焦" ∧ ¬(course False).region 2 "上焦" ∧
    ¬(course False).region 0 "下焦" := by
  exact ⟨compatible _,rfl,.inr (.inr (.inl ⟨rfl,rfl⟩)),
    by simp [course],by simp [course]⟩

/-- 如强求起始经唯一并硬置两病同例，则与两条起始经相冲。
    “非太阳伤寒”的限定不在此换成“非任何伤寒”。 -/
theorem two_starts {h : History} (ok : theory h) (w : h.warm) (c : h.cold)
    (only : ∀ a b, h.initial a → h.initial b → a = b) : False :=
  (by decide : "手太阴" ≠ "足太阳") (only _ _ (ok.1 w).1 (ok.2.1 c))

theorem nonexclusive :
    ∃ h, theory h ∧ h.warm ∧ h.cold ∧ h.initial "手太阴" ∧ h.initial "足太阳" :=
  ⟨course True,compatible _,trivial,trivial,.inl rfl,.inr ⟨trivial,rfl⟩⟩

/-- 同见后时点的下焦，缺病名与传变前件时，病初所在与起始经仍待定。 -/
def laterOnly : History where
  warm := False
  cold := True
  initial a := a = "足太阳"
  region t a := a = "下焦" ∧ t = 2
  untreated _ _ := False
  urgent _ := False
  lungReverse _ := False

theorem no_reverse :
    (∃ h, theory h ∧ h.region 2 "下焦" ∧ h.region 0 "上焦" ∧ h.initial "手太阴") ∧
    (∃ h, theory h ∧ h.region 2 "下焦" ∧ ¬h.region 0 "上焦" ∧ ¬h.initial "手太阴") := by
  refine ⟨⟨course False,compatible _,stages_live.2.2.1,.inl ⟨rfl,by decide⟩,.inl rfl⟩,
          ⟨laterOnly,?_,⟨rfl,rfl⟩,by simp [laterOnly],by simp [laterOnly]⟩⟩
  simp [theory,moves,laterOnly]

end MedicalHarness.Global.Books.WB.Stages
