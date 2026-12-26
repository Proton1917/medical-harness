import MedicalHarness.Studies.BC201
import MedicalHarness.Global.Semantics.Theory
import MedicalHarness.Global.Semantics.Scope

/-! 《神农本草经》中品二一一瓜蒂。近读参《本草崇原》，广读及上下分流参
《本草乘雅半偈》。两处注文均不据以删去本地“不消”。两读仅解释末句，
不改变前列主治或功效，不把可能之作用改作处置命令或发生记录。 -/
namespace MedicalHarness.Global.Books.BC.Guadi
open MedicalHarness.Studies MedicalHarness.Studies.BCCore

theorem anchored :
    has BC201.rows ⟨211,.main,"瓜蒂",.indication,"","","大水身面四肢浮腫"⟩ = true ∧
    has BC201.rows ⟨211,.main,"瓜蒂",.effect,"","下","水"⟩ = true ∧
    has BC201.rows ⟨211,.main,"瓜蒂",.effect,"","殺","蠱毒"⟩ = true ∧
    has BC201.rows ⟨211,.main,"瓜蒂",.indication,"","","欬逆上氣"⟩ = true ∧
    has BC201.rows ⟨211,.main,"瓜蒂",.indication,"","","及食諸果不消"⟩ = true ∧
    has BC201.rows ⟨211,.main,"瓜蒂",.condition,"","","病在胸腹中"⟩ = true ∧
    has BC201.rows ⟨211,.main,"瓜蒂",.effect,"病在胸腹中","","皆吐下之"⟩ = true := by decide

def domain (wide : Bool) (t : String) :=
  t = "食诸果不消" ∨ (wide = true ∧ t ∈ ["大水身面四肢浮肿","蛊毒","欬逆上气"])

/-- 同次发作中按所指分别给证，不能用甲病的病位或上下证据补足乙病。 -/
structure Context where
  present : Episode → String → Prop
  located : Episode → String → Prop
  direction : Episode → String → String → Prop

abbrev Effects := Episode → String → String → Prop

def Eligible (wide : Bool) (c : Context) (e : Episode) (t : String) :=
  domain wide t ∧ c.present e t ∧ c.located e t

def Applies (wide : Bool) (c : Context) : Effects := fun e t a =>
  Eligible wide c e t ∧ (a = "吐下" ∨ (wide = true ∧
    ((a = "吐" ∧ c.direction e t "近中以上") ∨ (a = "下" ∧ c.direction e t "近中以下"))))

/-- 皆量化域内每个有据所指。吐下作为合语不蕴涵分说任一项。 -/
def TheoryOf (wide : Bool) (c : Context) : Theory Effects := fun m =>
  ∀ e t a, Applies wide c e t a → m e t a

theorem support_iff (wide : Bool) (c : Context) (e : Episode) (t a : String) :
    Forced (TheoryOf wide c) (fun m => m e t a) ↔ Applies wide c e t a := by
  have least : TheoryOf wide c (Applies wide c) := fun _ _ _ h => h
  exact ⟨fun h => h.2 _ least, fun h => ⟨⟨_,least⟩,fun _ fit => fit _ _ _ h⟩⟩

theorem common_iff (c : Context) (e : Episode) (t a : String) :
    (∀ w, Forced (TheoryOf w c) (fun m => m e t a)) ↔
    t = "食诸果不消" ∧ c.present e t ∧ c.located e t ∧ a = "吐下" := by
  constructor
  · intro h
    have x := (support_iff _ _ _ _ _).mp (h false)
    simpa [Applies, Eligible, domain, and_assoc] using x
  · rintro ⟨t0,h,l,rfl⟩ w
    exact (support_iff _ _ _ _ _).mpr ⟨⟨.inl t0,h,l⟩,.inl rfl⟩

theorem distinct (e : Episode) :
    ∃ c : Context, Applies true c e "欬逆上气" "吐下" ∧
      ¬Applies false c e "欬逆上气" "吐下" ∧
      ¬Applies true c e "下水" "吐下" ∧ ¬Applies true c e "欬逆上气" "吐" := by
  refine ⟨⟨fun i _ => i = e,fun i _ => i = e,fun _ _ _ => False⟩,?_⟩
  simp [Applies, Eligible, domain]

theorem branch_iff (w : Bool) (c : Context) (e : Episode) (t : String) :
    (Applies w c e t "吐" ↔ Eligible w c e t ∧ w = true ∧ c.direction e t "近中以上") ∧
    (Applies w c e t "下" ↔ Eligible w c e t ∧ w = true ∧ c.direction e t "近中以下") := by
  simp [Applies]

theorem site_required {w c e t a} (h : Applies w c e t a) : c.located e t :=
  h.1.2.2

theorem target_required {w c e t a} (h : Applies w c e t a) :
    domain w t ∧ c.present e t := ⟨h.1.1,h.1.2.1⟩

theorem direction_required {w c e t a} (h : Applies w c e t a) (split : a ≠ "吐下") :
    w = true ∧ ((a = "吐" ∧ c.direction e t "近中以上") ∨
                (a = "下" ∧ c.direction e t "近中以下")) :=
  h.2.resolve_left split

/-- 本次病位不能移给另一发作，另一病候的病位也不能移到本次所指。 -/
theorem no_splicing (e : Episode) (t : String) (w : Bool)
    (siteEpisode : Episode) (siteTarget : String)
    (different : e ≠ siteEpisode ∨ t ≠ siteTarget) :
    let ctx : Context := ⟨fun i x => i = e ∧ x = t,
      fun i x => i = siteEpisode ∧ x = siteTarget, fun _ _ _ => False⟩
    ¬Applies w ctx e t "吐下" := by
  intro ctx h
  have wrong : e = siteEpisode ∧ t = siteTarget := site_required h
  exact different.elim (fun ne => ne wrong.1) (fun ne => ne wrong.2)

/-- 同一读法的所有具名目标都可触发。分流不预设每种病只有一种方向。 -/
theorem reachable (e : Episode) (t : String) (w : Bool) (included : domain w t) :
    ∃ c : Context, Applies w c e t "吐下" ∧
      (Applies w c e t "吐" ↔ w = true) ∧ ¬Applies w c e t "下" := by
  let c : Context := ⟨fun i x => i = e ∧ x = t, fun i x => i = e ∧ x = t,
    fun i x r => i = e ∧ x = t ∧ r = "近中以上"⟩
  have good : Eligible w c e t := ⟨included,⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩
  refine ⟨c,⟨good,.inl rfl⟩,?_,?_⟩
  · rw [(branch_iff _ _ _ _).1]
    simp [good,c] at *
  · intro h
    have dir := ((branch_iff _ _ _ _).2.mp h).2.2
    simp [c] at dir

end MedicalHarness.Global.Books.BC.Guadi
