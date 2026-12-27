import MedicalHarness.Unified.LayerCosts.Shared
import MedicalHarness.Unified.LayerCosts.ScopeCases
import MedicalHarness.Unified.LayerCosts.Cases.LinkBase

namespace MedicalHarness.Unified.LayerCosts.Link
open Global Global.Joint Irredundance Irredundance.Factor
open Scope Scope.Finite

/-- 五种取费范围中仍可能复用的原位置。 -/
def twoInputsMenu : List (List Nat) :=
  [[36253],[36253,40272],[40273],[40271,40272],[40271,40273]]

private def baseD : Terms := [16561,33957,37764,45640,48727,49494,55777,55778,55791]
private def firstQ : Terms := [-6434,33957,37777,49685]
private def fromB : Terms := [-6434,16561,33957,45640,48727,49494,55777,55778,55784,55791]
private def fromX : Terms := [16561,33957,45640,48727,49494,55777,55778,55780,55784,55791]

private abbrev missQ := val (firstQ.erase 37777)
private abbrev missB := val (fromB.erase 55784)
private abbrev missH := val (fromX.erase 45640)
private abbrev missX := val (fromX.erase 55784)

private theorem fill_eq (v : Terms) (y : Int) (m : y ∈ v) :
    put (val (v.erase y)) y = val v := by
  funext k
  by_cases e : k = y
  · subst k
    simp [put,val,m]
  · simp [put,val,e,List.mem_erase_of_ne e]

private theorem same (y : Int) : val [y] = (· = y) := by
  funext k
  simp [val]

private theorem sameArea :
    ((areas[4]?).getD []).map Arm.range =
    TwoInputs.ranges baseD 55784 (-6434) 55780 37777 45640 missQ missB missH missX := by
  have eq : ∀ y : Int, (fun x => x ∈ [y]) = (· = y) := same
  have h1 := fill_eq firstQ 37777 (by decide)
  have h2 := fill_eq fromB 55784 (by decide)
  have h3 := fill_eq fromX 45640 (by decide)
  have h4 := fill_eq fromX 55784 (by decide)
  have two (h : Int) : (fun y => y ∈ [none,some h]) = (fun p => p = none ∨ p = some h) := by
    funext x; simp
  have one (h : Int) : (fun y => y ∈ [some h]) = (· = some h) := by
    funext x; simp
  change ([
    ⟨firstQ,firstQ.erase 37777,[none,some 37777],[],[],[(baseD,[55784])]⟩,
    ⟨fromB,fromB.erase 55784,[none,some 55784],[[-6434]],[],[(baseD,[55784])]⟩,
    ⟨fromB,fromB.erase 55784,[some 55784],[],[],[]⟩,
    ⟨fromX,fromX.erase 45640,[none,some 45640],[],[],[(baseD,[55784])]⟩,
    ⟨fromX,fromX.erase 55784,[none,some 55784],[[55780]],[],[(baseD,[55784])]⟩
    ] : List Arm).map Arm.range = _
  simp only [TwoInputs.ranges, TwoInputs.through, TwoInputs.outlet, Arm.range, List.map_cons,
    List.map_nil, missQ, missB, missH, missX, h1,h2,h3,h4, same, one, two]
  rfl

private theorem sub_terms {a b : Terms} (h : subset a b) : contains (val b) a := by
  simpa only [subset,List.all_eq_true,List.contains_iff_mem] using h

private theorem apply_law {a : Val Int} {l : Terms} {y : Int}
    (m : (⟨l,some y⟩ : Law Int) ∈ laws) (ok : source a) (b : contains a l) : a y := by
  obtain ⟨z,g,p⟩ := ok.2 _ m b
  exact (Option.some.inj (show some y = some z from g)).symm ▸ p

private theorem gap {xs l : Terms} {y : Int} (valid : model laws xs) (mem : y ∈ xs)
    (miss : y ∉ xs.erase y) (body : subset l (xs.erase y))
    (law : (⟨l,some y⟩ : Law Int) ∈ laws) :
    Section.Hole source Replay.consistent (val (xs.erase y)) y := by
  refine ⟨fun ok => miss (apply_law law ok (sub_terms body)),?_,?_,miss⟩
  · exact fun x hx hn => (model_ok valid).1 x (List.mem_of_mem_erase hx) (List.mem_of_mem_erase hn)
  · rw [fill_eq _ _ mem]
    exact model_ok valid

private theorem pop {x : Int} {a : Terms} (miss : x ∉ a) :
    erase (val (x :: a)) x = val a := by
  funext y
  by_cases e : y = x
  · subst y; simp [val,erase,miss]
  · simp [val,erase,e]

set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

private theorem witnesses :
    Section.Hole source Replay.consistent missQ 37777 ∧
    Section.Hole source Replay.consistent missB 55784 ∧
    Section.Hole source Replay.consistent missH 45640 ∧
    Section.Hole source Replay.consistent missX 55784 ∧
    source (erase missQ (-6434)) ∧ source (erase missH 55780) ∧
    sub (erase missB (-6434)) (val baseD) ∧ sub (erase missX 55780) (val baseD) ∧
    (∀ a, source a → contains a baseD → a (-6434) ∨ a 55780 → a 55784) ∧
    (∃ a, source a ∧ contains a baseD ∧ a 37777 ∧ a 45640 ∧ ¬a 55784) := by
  have q : model laws firstQ := by decide +kernel
  have b : model laws fromB := by decide +kernel
  have x : model laws fromX := by decide +kernel
  have lq : (⟨[-6434,49685],some 37777⟩ : Law Int) ∈ laws := List.mem_of_getElem? (i:=384) rfl
  have lb : (⟨[-6434,49494,55777,55778],some 55784⟩ : Law Int) ∈ laws :=
    List.mem_of_getElem? (i:=432) rfl
  have lh : (⟨[49494,55777,55778,55780],some 45640⟩ : Law Int) ∈ laws :=
    List.mem_of_getElem? (i:=429) rfl
  have lx : (⟨[49494,55777,55778,55780],some 55784⟩ : Law Int) ∈ laws :=
    List.mem_of_getElem? (i:=431) rfl
  refine ⟨gap q (y:=37777) (l:=[-6434,49685]) (by decide) (by decide) (by decide) lq,
    gap b (y:=55784) (l:=[-6434,49494,55777,55778]) (by decide) (by decide) (by decide) lb,
    gap x (y:=45640) (l:=[49494,55777,55778,55780]) (by decide) (by decide) (by decide) lh,
    gap x (y:=55784) (l:=[49494,55777,55778,55780]) (by decide) (by decide) (by decide) lx,
    ?_,?_,?_,?_,?_,?_⟩
  · change source (erase (val (-6434 :: [33957,49685])) (-6434))
    rw [pop (by decide)]
    exact model_ok (by decide +kernel)
  · have ee : erase missH 55780 = val [16561,33957,48727,49494,55777,55778,55784,55791] := by
      change erase (val [16561,33957,48727,49494,55777,55778,55780,55784,55791]) 55780 = _
      funext i
      apply propext
      simp only [erase,val,List.mem_cons,List.not_mem_nil,or_false]
      constructor <;> intro hx <;> omega
    rw [ee]
    exact model_ok (by decide +kernel)
  · intro i hi
    change i ∈ baseD
    change i ∈ [-6434,16561,33957,45640,48727,49494,55777,55778,55791] ∧ i ≠ -6434 at hi
    simp only [baseD,List.mem_cons,List.not_mem_nil,or_false] at *
    omega
  · intro i hi
    change i ∈ baseD
    change i ∈ [16561,33957,45640,48727,49494,55777,55778,55780,55791] ∧ i ≠ 55780 at hi
    simp only [baseD,List.mem_cons,List.not_mem_nil,or_false] at *
    omega
  · intro a ok bg ha
    have f := bg 49494 (by decide)
    have g := bg 55777 (by decide)
    have h := bg 55778 (by decide)
    rcases ha with ha|ha
    · apply apply_law lb ok
      simp [contains]
      grind
    · apply apply_law lx ok
      simp [contains]
      grind
  · refine ⟨val (37777 :: baseD), model_ok (by decide +kernel), ?_,by unfold val; decide,by unfold val; decide,by unfold val; decide⟩
    exact fun _ m => .tail _ m


/-- 两种输入都要求 55784。除去已经计过的律，第五组还须实付一条。 -/
theorem twoInputsEntry {B : Type} {rs : List (Rule B)} {hidden : Val B → Prop}
    (e : Exact rs source Replay.consistent hidden) {kept : List (Rule B)}
    (pick : Nat → Rule B) (only : Only rs kept pick 4 twoInputsMenu) :
    Entry rs kept 4 1 := by
  have area : ranges 4 = _ := sameArea
  unfold Only at only
  rw [area] at only
  obtain ⟨gu,gv,gw,gz,ou,ow,rv,rz,force,w⟩ := witnesses
  have pay : ∃ s ∈ TwoInputs.ranges baseD 55784 (-6434) 55780 37777 45640 missQ missB missH missX,
      ∃ c, Pays source rs s c ∧ c ∉ kept := by
    refine TwoInputs.additional e gu gv gw gz ou ow rv rz
      (by unfold missB val; decide) (by unfold missX val; decide)
      (by unfold missB val; decide) (by unfold missH val; decide) force w
      (· ∈ kept) (pick 36253) (pick 40272) (pick 40273) (pick 40271) ?_ ?_ ?_ ?_ ?_
    · intro c hc used
      obtain ⟨k,hk,eq⟩ := only 0 c hc _ rfl used
      obtain rfl := List.mem_singleton.mp (show k ∈ [36253] from hk)
      exact eq.symm
    · intro c hc used
      obtain ⟨k,hk,eq⟩ := only 1 c hc _ rfl used
      change k ∈ [36253,40272] at hk
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
      rcases hk with rfl|rfl
      · exact .inl eq.symm
      · exact .inr eq.symm
    · intro c hc used
      obtain ⟨k,hk,eq⟩ := only 2 c hc _ rfl used
      obtain rfl := List.mem_singleton.mp (show k ∈ [40273] from hk)
      exact eq.symm
    · intro c hc used
      obtain ⟨k,hk,eq⟩ := only 3 c hc _ rfl used
      change k ∈ [40271,40272] at hk
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
      rcases hk with rfl|rfl
      · exact .inl eq.symm
      · exact .inr eq.symm
    · intro c hc used
      obtain ⟨k,hk,eq⟩ := only 4 c hc _ rfl used
      change k ∈ [40271,40273] at hk
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
      rcases hk with rfl|rfl
      · exact .inl eq.symm
      · exact .inr eq.symm
  obtain ⟨s,hs,c,hc,fresh⟩ := pay
  refine ⟨⟨ranges 4,[c],[],1⟩,⟨by simp,?_,?_,by simp⟩,rfl,rfl⟩
  · intro z hz
    obtain rfl := List.mem_singleton.mp (show z ∈ [c] from hz)
    exact ⟨s,area.symm ▸ hs,hc⟩
  · intro z hz paid
    obtain rfl := List.mem_singleton.mp (show z ∈ [c] from hz)
    exact (fresh paid).elim

end MedicalHarness.Unified.LayerCosts.Link
