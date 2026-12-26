import MedicalHarness.Studies.SW66

/-! 《六微旨》按中见词核对每一格；《针解》候法仅在所列观察义下试验。
    同一分可有多个观察目标。各候选不自动变成正文断言。 -/
namespace MedicalHarness.Global.Books.SW
open MedicalHarness.Studies.SW66
open Qi

/-- 这里是《六微旨》六处的中见名，不从上下或面向推演中见。 -/
def middle : Qi → Qi
  | shaoyang => jueyin
  | yangming => taiyin
  | taiyang => shaoyin
  | jueyin => shaoyang
  | shaoyin => taiyang
  | taiyin => yangming

/-- 旧分项错配的负对照。不将这张表作为原读。 -/
def shiftedMiddle : Qi → Qi
  | shaoyang => jueyin
  | yangming => shaoyin
  | taiyang => taiyin
  | jueyin => shaoyang
  | shaoyin => yangming
  | taiyin => taiyang

theorem middle_agreement (q : Qi) :
    middle (middle q) = q ∧ shiftedMiddle (shiftedMiddle q) = q ∧
    (middle q = shiftedMiddle q ↔ q = shaoyang ∨ q = jueyin) := by
  cases q <;> decide

theorem middle_sources :
    cycle.map (fun q => (q.label,(middle q).label)) =
      [("厥阴","少阳"),("少阴","太阳"),("太阴","阳明"),
       ("少阳","厥阴"),("阳明","太阴"),("太阳","少阴")] := by decide

/-- 一个数位和一分位是不同坐标。取第三组人、第四组时的第一分，
    以《太素》杨注的四处候法做条件试验，具体观察仍保留复合描述。 -/
abbrev Division := Fin 9 × Fin 9

def humanOne : Division := (2,0)
def seasonsOne : Division := (3,0)

def probes : List (Division × String) :=
  [(humanOne,"动静"), (humanOne,"齿"), (humanOne,"泄多血少"),
   (seasonsOne,"相反"), (seasonsOne,"四方作解")]

def Represents (R : Division → String → Prop) := ∀ p ∈ probes, R p.1 p.2

theorem probes_fit :
    ∃ R, Represents R ∧ ¬R humanOne "相反" ∧ ¬R seasonsOne "齿" :=
  ⟨fun p v => (p,v) ∈ probes, fun _ h => h, by decide⟩

/-- 同组同分与每分只许一个观察目标是不同前提。 -/
theorem multiple_targets {R} (h : Represents R) :
    ¬(∀ d a b, R d a → R d b → a = b) := by
  intro unique
  have clash := unique humanOne "动静" "齿"
    (h (humanOne,"动静") (by decide)) (h (humanOne,"齿") (by decide))
  exact (by decide : "动静" ≠ "齿") clash

/-- “五分以候缓急”有分位而未给上位组。已存观察和本句候法可同时保留，
    对上位赋值仍至少有两种模型。见证中的两组不构成校补建议。 -/
def addRate (g : Fin 9) (d : Division) (v : String) :=
  (d,v) ∈ probes ∨ (d = (g,4) ∧ v = "缓急")

theorem rate_open (g j : Fin 9) (diff : g ≠ j) :
    Represents (addRate g) ∧ addRate g (g,4) "缓急" ∧
    Represents (addRate j) ∧ addRate j (j,4) "缓急" ∧ ¬addRate j (g,4) "缓急" := by
  refine ⟨fun _ h => .inl h, .inr ⟨rfl,rfl⟩, fun _ h => .inl h, .inr ⟨rfl,rfl⟩, ?_⟩
  simp [addRate,probes,diff]

/-- 前句明确三百六十五络，后句有三百六十五节气。即便两列都给定 365 个
    不同位置，且共享对象域，逐位相同仍须另证。 -/
abbrev ListOf365 := Fin 365 → Bool × Fin 365

def DistinctSites (v : ListOf365) := ∀ i j, v i = v j → i = j

theorem count_does_not_align :
    ∃ a b c : ListOf365, DistinctSites a ∧ DistinctSites b ∧ DistinctSites c ∧
      (∀ i, a i = b i) ∧ (∀ i j, a i ≠ c j) := by
  exact ⟨fun i => (false,i),fun i => (false,i),fun i => (true,i),
    fun _ _ e => congrArg Prod.snd e,fun _ _ e => congrArg Prod.snd e,
    fun _ _ e => congrArg Prod.snd e,fun _ => rfl,
    fun _ _ e => Bool.noConfusion (congrArg Prod.fst e)⟩

end MedicalHarness.Global.Books.SW
