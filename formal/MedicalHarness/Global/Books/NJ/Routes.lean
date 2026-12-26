import MedicalHarness.Studies.NJ53
import MedicalHarness.Studies.LS42
import MedicalHarness.Studies.Conflict

/-! 《灵枢·病传》与《难经》五十三难。全表保留所有路径，含两条「假令」。
仅试设选定路径上的每一步都必须符合一个只看当前部位的后继函数。
此要求比所胜、母子两种不同的传法强，也不见于《病传》原句。 -/
namespace MedicalHarness.Global.Books.NJ.Routes
open MedicalHarness.Studies

def site (s : String) := if s = "腎" then "肾" else if s = "小腸" then "小肠" else s

def steps (r : LS42.Course) : NJ53.Edges :=
  let stops := (r.visits.map Prod.snd).map site
  (site r.start :: stops).zip stops

def paths := LS42.routes.map steps ++ [NJ53.overcomes, NJ53.nourishes]

/-- 同一部位可以有多个去向，不把一条路径上的相邻直接改作对所有病例的规定。 -/
def follows (table : List NJ53.Edges) (f : String → String) :=
  ∀ p ∈ table, ∀ x y, (x,y) ∈ p → f x = y

def agrees (p q : NJ53.Edges) :=
  p.all fun a => q.all fun b => a.1 != b.1 || a.2 == b.2

theorem agrees_iff (p q : NJ53.Edges) :
    agrees p q = true ↔ ∀ x y z, (x,y) ∈ p → (x,z) ∈ q → y = z := by
  simp only [agrees,List.all_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq]
  constructor
  · intro h x y z a b
    exact (h (x,y) a (x,z) b).resolve_left (fun bad => bad rfl)
  · rintro h ⟨x,y⟩ a ⟨k,z⟩ b
    by_cases e : x = k
    · subst k
      exact .inr (h x y z a b)
    · exact .inl e

/-- 好的全表可以直接从合并边中取后继。反过来，不可行必有两条同起异终的边。
因此各路径自身通过时，所有极小冲突都恰由一对路径见证。 -/
theorem joint_iff (table : List NJ53.Edges) :
    (∃ f, follows table f) ↔ ∀ p ∈ table, ∀ q ∈ table, agrees p q = true := by
  constructor
  · rintro ⟨f,h⟩ p a q b
    exact (agrees_iff p q).mpr fun x y z u v => (h p a x y u).symm.trans (h q b x z v)
  · intro h
    classical
    have possible : ∀ x, ∃ v, ∀ p ∈ table, ∀ y, (x,y) ∈ p → v = y := by
      intro x
      by_cases seen : ∃ p ∈ table, ∃ y, (x,y) ∈ p
      · obtain ⟨p,a,y,b⟩ := seen
        exact ⟨y,fun q c z d => (agrees_iff p q).mp (h p a q c) x y z b d⟩
      · exact ⟨x,fun p a y b => (seen ⟨p,a,y,b⟩).elim⟩
    exact ⟨fun x => (possible x).choose,fun p a x y => (possible x).choose_spec p a y⟩

theorem minimal_pair (p q : NJ53.Edges) (hp : agrees p p) (hq : agrees q q)
    (bad : agrees p q = false) :
    (¬∃ f, follows [p,q] f) ∧ (∃ f, follows [p] f) ∧ (∃ f, follows [q] f) := by
  simp only [joint_iff,List.mem_cons, List.not_mem_nil]
  simp [bad,hp,hq]

set_option maxHeartbeats 1200000 in
theorem inventory : paths.length = 9 ∧ (paths.map List.length).sum = 31 ∧
    (paths.all (fun p => agrees p p)) = true ∧
    ((paths.flatMap fun p => paths.filter fun q => !agrees p q).length = 36) ∧
    agrees paths[0] paths[5] = false ∧ agrees paths[0] paths[7] = true ∧
    agrees paths[7] paths[8] = false := by decide

theorem impossible : ¬∃ f, follows paths f := by
  rintro ⟨f,h⟩
  have a : f "心" = "肺" := h paths[0] (List.getElem_mem _) _ _ (by decide)
  have b : f "心" = "小肠" := h paths[5] (List.getElem_mem _) _ _ (by decide)
  exact (by decide : "肺" ≠ "小肠") (a.symm.trans b)

def passes (table : List NJ53.Edges) := table.all fun p => table.all (agrees p)

theorem pass_iff (table : List NJ53.Edges) :
    passes table = true ↔ ∃ f, follows table f := by
  simp only [passes,joint_iff,List.all_eq_true]

theorem coverage (keep : NJ53.Edges → Bool) :
    paths.filter keep ∈ Conflict.subsets paths := Conflict.subsets_cover paths keep

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
theorem tally : (Conflict.subsets paths).length = 512 ∧
    ((Conflict.subsets paths).filter passes).length = 59 ∧
    ((Conflict.subsets (paths.take 7)).filter passes).length = 56 ∧
    ((Conflict.subsets (paths.drop 7)).filter passes).length = 3 := by decide

end MedicalHarness.Global.Books.NJ.Routes
