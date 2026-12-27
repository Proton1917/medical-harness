import MedicalHarness.Unified.LayerCosts.Cases.BetaCases

namespace MedicalHarness.Unified.LayerCosts.Beta
open Global Global.Joint Irredundance Irredundance.Factor SupportPath Scope.Finite

set_option maxHeartbeats 12000000
set_option maxRecDepth 4096

theorem covered {v w : Terms} : subset v w = true ↔ sub (val v) (val w) := by
  simp only [subset,List.all_eq_true,List.contains_iff_mem]
  rfl

def bad (w : Terms) (y : Int) : Bool :=
  laws.any fun r => r.gives == some y && subset r.needs w

theorem bad_sound {w : Terms} {y : Int} (badW : bad w y) (no : ¬val w y) :
    ¬source (val w) := by
  intro ok
  obtain ⟨r,m,h⟩ := List.any_eq_true.mp badW
  obtain ⟨head,all⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨z,out,on⟩ := ok.2 r m (covered.mp all)
  exact no (Option.some.inj (out.symm.trans (eq_of_beq head)) ▸ on)

def cut (w : Terms) (y : Int) := w.filter fun x => x != y

theorem cut_eq (w : Terms) (y : Int) : val (cut w y) = erase (val w) y := by
  funext x
  simp [val,cut,erase]

def cell (b : Bool) (i y : Int) :=
  let v := row b i
  let d := reject y
  (if v.contains y then bad (cut v y) y else subset v d) &&
    (keys.all fun j => i == j || (v.all fun x => x == y || !(row b j).contains x || d.contains x))

theorem models : model laws [] ∧ (cols.all fun y => model laws (reject y) && !(reject y).contains y) ∧
    ∀ b : Bool, keys.all fun i => model laws (row b i) := by decide +kernel

theorem checks : ∀ b : Bool, keys.all fun i => cols.all fun y => cell b i y := by decide +kernel

theorem key {b : Bool} {i x : Int} (h : (data b).row i x) : i ∈ keys := by
  apply Classical.byContradiction
  intro n
  change x ∈ row b i at h
  simp [row,n] at h

theorem valid (b : Bool) : (data b).Valid source Replay.consistent := by
  have rows (i) : source ((data b).row i) := by
    by_cases h : i ∈ keys
    · exact model_ok (List.all_eq_true.mp (models.2.2 b) i h)
    change source (val (row b i))
    rw [show row b i = [] by simp [row,h]]
    exact model_ok models.1
  have get (i) (hi : i ∈ keys) (y) (hy : (data b).col y) :=
    Bool.and_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp (checks b) i hi) y hy)
  refine ⟨rows,?_,?_,?_,?_⟩
  · intro y hy i hi
    have badCell := (get i (key hi) y hy).1
    rw [if_pos (List.contains_iff_mem.mpr hi)] at badCell
    refine ⟨fun x u v => (rows i).1 x u.1 v.1,?_⟩
    change ¬source (erase (val (row b i)) y)
    rw [← cut_eq]
    apply bad_sound badCell
    rw [cut_eq]
    exact fun h => h.2 rfl
  · intro y hy
    obtain ⟨ok,no⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp models.2.1 y hy)
    exact ⟨model_ok ok,fun h => by rw [List.contains_iff_mem.mpr h] at no; contradiction⟩
  · intro y hy i off x hx
    have inc := (get i (key hx) y hy).1
    rw [if_neg (fun h => off (List.contains_iff_mem.mp h))] at inc
    exact covered.mp inc x hx
  · intro y hy i j diff x hx
    have chk := (get i (key hx.1.1) y hy).2
    have rowcheck := (Bool.or_eq_true_iff.mp (List.all_eq_true.mp chk j (key hx.2))).resolve_left
      (fun h => diff (eq_of_beq h))
    have yes := List.all_eq_true.mp rowcheck x hx.1.1
    simp only [Bool.or_eq_true,List.contains_iff_mem,beq_iff_eq,Bool.not_eq_true'] at yes
    exact yes.resolve_left (fun p => p.elim hx.1.2 (fun h => by
      rw [List.contains_iff_mem.mpr hx.2] at h
      contradiction))

theorem matches_data (b : Bool) : TwoContexts.Matches (data b) := by
  have chk : ∀ k : Bool, ∀ c ∈ PairBudget.ten, ∀ y ∈ c.cols,
      y ∈ cols ∧ (∀ i ∈ c.rows, i ∈ keys) ∧ (∀ i ∈ keys, y ∈ row k i ↔ i ∈ c.rows) :=
    by decide +kernel
  intro c m y hy
  obtain ⟨col,all,iff⟩ := chk b c m y hy
  refine ⟨col,?_⟩
  funext i
  exact propext ⟨fun h => (iff i (key h)).mp h,fun h => (iff i (all i h)).mpr h⟩

theorem row_top (b : Bool) (i : Int) : sub ((data b).row i) (val (top b)) := by
  have chk : ∀ k : Bool, keys.all fun x => subset (row k x) (top k) := by decide +kernel
  exact fun x h => covered.mp (List.all_eq_true.mp (chk b) i (key h)) x h

theorem row_union (b : Bool) (i : Int) : sub ((data b).row i) (val betaTop) := by
  have chk : ∀ k : Bool, subset (top k) betaTop := by decide +kernel
  exact fun x h => covered.mp (chk b) x (row_top b i x h)

theorem col_base {b : Bool} {y : Int} (hy : (data b).col y) :
    sub (val alphaTop) ((data b).reject y) := by
  have chk : cols.all fun j => subset alphaTop (reject j) := by decide +kernel
  exact covered.mp (List.all_eq_true.mp chk y hy)

variable {B : Type} {rs : List (Clause Int B)} {r : Clause Int B} {hidden : Val B → Prop}

theorem Paid.on (p : Paid rs r) : contains (ext rs (val betaTop)) r.needs := by
  rcases p with ⟨b,_,_,i,y,_,_,_,u,_⟩ | ⟨_,⟨i,u⟩,_⟩
  · exact fun x h => ext_mono rs (fun z hz => row_union b i z hz.1) x (u x h)
  · exact fun x h => ext_mono rs (row_union false i) x (u x h)

theorem Paid.no_alpha (p : Paid rs r) (e : Exact rs source Replay.consistent hidden)
    (mem : r ∈ rs) : ¬contains (ext rs (val alphaTop)) r.needs := by
  rcases p with ⟨b,_,_,u⟩ | ⟨read,_⟩
  · exact u.excludes e (valid b) mem (fun _ hy => col_base hy)
  · exact fun h => (by decide : (36486:Int) ∉ alphaTop) (h _ read)

theorem Paid.no_gamma (p : Paid rs r) (off : Sum.inl 36486 ∉ r.needs)
    {z : Int ⊕ B} (head : r.gives = some z) (atBase : ext rs (val alphaTop) z) : False := by
  rcases p with ⟨_,_,_,_,_,_,col,_,_,out,no,_⟩ | ⟨read,_⟩
  · obtain rfl := Option.some.inj (out.symm.trans head)
    exact no (ext_mono rs (col_base col) _ atBase)
  · exact off read

theorem Paid.to_three (e : Exact rs source Replay.consistent hidden) (p : Paid rs r)
    (mem : r ∈ rs) :
    ¬contains (ext rs (val threeTop)) r.needs ∨ contains (ext rs (val ghTop)) r.needs := by
  rcases p with ⟨b,_,_,i,y,z,hy,atRow,u,out,no,_⟩ | ⟨read,_⟩
  · by_cases special : y = 58215
    · subst y
      have chk : ∀ k : Bool, ∀ j ∈ keys, (58215 : Int) ∈ row k j → subset (row k j) ghTop :=
        by decide +kernel
      have le := covered.mp (chk b i (key atRow) atRow)
      exact .inr fun x h => ext_mono rs (fun j hj => le j hj.1) x (u x h)
    · have chk : ∀ j ∈ cols, j ≠ 58215 → subset threeTop (reject j) := by decide +kernel
      have le := covered.mp (chk y hy special)
      left
      intro on
      obtain ⟨w,hw,here⟩ := e.model ((valid b).counter y hy).1 r mem
        (fun x h => ext_mono rs le x (on x h))
      exact no (Option.some.inj (hw.symm.trans out) ▸ here)
  · exact .inl fun h => (by decide : (36486 : Int) ∉ threeTop) (h _ read)

end MedicalHarness.Unified.LayerCosts.Beta
