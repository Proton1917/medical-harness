import MedicalHarness.Studies.LS60
import MedicalHarness.Studies.LS78
import MedicalHarness.Studies.SWMore21
import MedicalHarness.Studies.Conflict
import MedicalHarness.Global.Books.NJ.Routes

/-! 五走与五禁。旧表的多食禁令既不当作“走”的逆命题，也不把单独的“入”
归入同一谓词。只在五味、五走两个名录间检验方向值能否共用。 -/
namespace MedicalHarness.Global.Correspondence
open MedicalHarness.Studies
open MedicalHarness.Global.Books.NJ.Routes

def first := LS60.flavors.map fun (taste,site,_) => (taste,site)
def last := LS78.goes

def routes := first ++ last

def recorded (taste site : String) := (taste,site) ∈ routes

def fixed (selectTaste : String → Prop) (m : String → String → Prop) :=
  (∀ a b, recorded a b → m a b) ∧
  ∀ a b c, selectTaste a → m a b → m a c → b = c

/-- 当味的去向不是函数时，可以用一个关系同时保存不同篇的全部肯定判断。 -/
theorem permits_both : fixed (fun _ => False) recorded ∧
    recorded "苦" "骨" ∧ recorded "苦" "血" ∧ recorded "鹹" "骨" ∧ recorded "鹹" "血" := by
  refine ⟨⟨fun _ _ => id,fun _ _ _ h => h.elim⟩,?_⟩
  unfold recorded
  decide

theorem scoped_iff (keep : String → Prop) :
    (∃ m, fixed keep m) ↔ ¬keep "苦" ∧ ¬keep "鹹" := by
  constructor
  · obtain ⟨a,b,c,d⟩ := permits_both.2
    rintro ⟨_,h,u⟩
    exact ⟨fun k => (by decide : "骨" ≠ "血") (u _ _ _ k (h _ _ a) (h _ _ b)),
           fun k => (by decide : "骨" ≠ "血") (u _ _ _ k (h _ _ c) (h _ _ d))⟩
  · rintro ⟨b,s⟩
    refine ⟨recorded,fun _ _ => id,?_⟩
    intro a x y choose h g
    have good : ∀ i ∈ routes, ∀ j ∈ routes, i.1 = j.1 →
        i.1 ≠ "苦" → i.1 ≠ "鹹" → i.2 = j.2 := by decide
    exact good (a,x) h (a,y) g rfl (fun e => b (e ▸ choose)) (fun e => s (e ▸ choose))

def options := Conflict.subsets (first.map Prod.fst)
def passes (ks : List String) := !ks.contains "苦" && !ks.contains "鹹"

theorem alignment (ks : List String) :
    passes ks ↔ ∃ m, fixed (· ∈ ks) m := by
  simp [passes,scoped_iff]

theorem subsets_count : options.length = 32 ∧ options.Nodup ∧
    (options.filter passes).length = 8 := by decide

theorem no_merger :
    ¬∃ f, follows [first,last] f := by
  rintro ⟨f,h⟩
  have a := h first (by simp) "苦" "骨" (by decide)
  have b := h last (by simp) "苦" "血" (by decide)
  exact (by decide : "骨" ≠ "血") (a.symm.trans b)

/-- 原来《素问》专题只列多食禁令，不能以相应关系为理由消掉“多”字。 -/
def avoid := (SWMore21.columnsRules.filter (·.line == 507)).map fun r => r.gives

theorem avoid_table : avoid = [⟨.ban,"多食辛"⟩,⟨.ban,"多食咸"⟩,⟨.ban,"多食苦"⟩,
    ⟨.ban,"多食甘"⟩,⟨.ban,"多食酸"⟩] := by decide

theorem excess_scope : (∃ ate much goes sign : Prop,
    LS60.Law ate much goes sign ∧ ate ∧ ¬much ∧ ¬sign) :=
  ⟨True,False,True,False,⟨fun _ => trivial,id,id⟩,trivial,id,id⟩

end MedicalHarness.Global.Correspondence
