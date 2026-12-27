import MedicalHarness.Unified.LayerCosts.Cases.SixData
import MedicalHarness.Unified.LayerCosts.Cases.LinkBase

namespace MedicalHarness.Unified.LayerCosts.Six
open Global Global.Joint Irredundance Irredundance.Factor SupportPath Scope Scope.Finite

variable {B : Type} {rs kept : List (Clause Int B)} {hidden : Val B → Prop}
  {g : List (Edge Int Int)} {a : Edge Int Int}

private theorem first_ok : (block early).Valid source Replay.consistent :=
  valid early fun _ h => List.mem_cons_of_mem _ h

private theorem last_ok : (block [48727]).Valid source Replay.consistent :=
  valid [48727] (by decide)

private def supply (rs : List (Clause Int B)) (a : Edge Int Int) (r : Clause Int B) :=
  (∃ z, r.gives = some z ∧ (block targets).edge rs r z = a) ∧
    ∃ s ∈ cells, Pays source rs s r

private theorem first_three (net : Network (block early) rs g) (ha : a ∈ g) :
    ∃ r, supply rs a r := by
  obtain ⟨r,mem,u⟩ := net.actual a ha
  obtain ⟨i,y,col,cell,paid⟩ := of_path first_ok mem u
  obtain ⟨_,_,z,_,_,_,head,_,edge,_⟩ := u
  refine ⟨r,⟨z,head,edge⟩,placed (List.mem_cons_of_mem _ col) cell paid ?_⟩
  rintro rfl _
  exact (show (48727 : Int) ∉ early by decide).elim col

private theorem no_exit (net : Network (block early) rs g) (s : Val Int) :
    Edge.out s 48727 ∉ g := by
  intro h
  obtain ⟨_,_,_,y,z,col,_,_,_,_,edge,kind⟩ := net.actual _ h
  cases z with
  | inl x =>
    have xy : x = y := kind
    have xh : x = 48727 := (Edge.out.inj edge).2
    subst x
    subst y
    exact (show (48727 : Int) ∉ early by decide).elim col
  | inr b => cases edge

private theorem before (net : Network (block early) rs g) (s t : Val Int)
    (h : Edge.rise s t ∈ g) : ¬t 49494 := by
  obtain ⟨_,_,_,y,z,col,_,_,_,off,edge,_⟩ := net.actual _ h
  have no : y ∉ row 49494 :=
    (show ∀ x ∈ early, x ∉ row 49494 by decide +kernel) y col
  have le := first_ok.outside y col 49494 no
  cases z with
  | inl x => cases edge
  | inr b =>
    rw [←(Edge.rise.inj edge).2]
    exact fun hit => off (ext_mono rs le _ hit)

private def usable : Edge Int Int → Prop
  | .out _ _ => True
  | .rise u _ => u 49219

/-- 最后一列用的隐律即使沿其他行找到，其启动集仍须含首行。
    因而能在首行触发，且显前件仍不含被挖去的这一列。 -/
private theorem fourth (net : Network (block [48727]) rs g) (ha : a ∈ g)
    (select : usable a) : ∃ r, supply rs a r := by
  obtain ⟨r,mem,u⟩ := net.actual a ha
  obtain ⟨i,y,z,col,cell,on,head,off,edge,k⟩ := u
  obtain rfl := List.mem_singleton.mp (show y ∈ [48727] from col)
  refine ⟨r,⟨z,head,edge⟩,?_⟩
  cases z with
  | inl x =>
    obtain rfl := (show x = 48727 from k)
    apply placed (i := i) (y := 48727) List.mem_cons_self cell _ (fun _ _ => head)
    refine ⟨mem,last_ok.rows i,?_,(body.mp on).1,⟨_,head,.inr rfl,?_⟩,?_,?_⟩
    · exact fun q h => ext_mono rs (fun _ z => z.1) q (on q h)
    · rintro _ h
      obtain rfl := List.mem_singleton.mp h
      exact off
    · simp [pathRange]
    · simp [pathRange]
  | inr b =>
    rw [←edge] at select
    have run : (block [48727]).start rs r 49219 := select
    have active : (48727 : Int) ∈ row 49219 := by decide +kernel
    apply placed (i := 49219) (y := 48727) List.mem_cons_self active _ (fun _ ne => (ne rfl).elim)
    refine ⟨mem,last_ok.rows 49219,run,?_,⟨_,head,.inl rfl,?_⟩,?_,?_⟩
    · exact fun x hx => ⟨run _ hx,((body.mp on).1 x hx).2⟩
    · rintro _ h
      obtain rfl := List.mem_singleton.mp h
      exact off
    · simp [pathRange]
    · simp [pathRange]

private theorem choose_rules (nd : g.Nodup) (has : ∀ a ∈ g, ∃ r, supply rs a r) :
    ∃ l : List (Clause Int B), l.Nodup ∧ l.length = g.length ∧
      ∀ r ∈ l, ∃ s ∈ cells, Pays source rs s r := by
  classical
  have choose (a) : ∃ r, a ∈ g → supply rs a r := by
    by_cases h : a ∈ g
    · obtain ⟨r,m⟩ := has a h
      exact ⟨r,fun _ => m⟩
    exact ⟨⟨[],none⟩,fun m => (h m).elim⟩
  let pick a := Classical.choose (choose a)
  have ok (a) (m : a ∈ g) : supply rs a (pick a) := Classical.choose_spec (choose a) m
  refine ⟨g.map pick,?_,List.length_map pick,?_⟩
  · rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ nd
    intro a b ha hb ne same
    obtain ⟨z,h,u⟩ := (ok a ha).1
    obtain ⟨w,k,v⟩ := (ok b hb).1
    rw [same] at h u
    rw [Option.some.inj (h.symm.trans k)] at u
    exact ne (u.symm.trans v)
  intro r hr
  obtain ⟨a,h,rfl⟩ := List.mem_map.mp hr
  exact (ok a h).2

/-- 前三列九个位置和末列两个新位置在同一份候选中确为不同的律。 -/
theorem eleven (e : Exact rs source Replay.consistent hidden) :
    ∃ l : List (Clause Int B), l.Nodup ∧ 11 ≤ l.length ∧
      ∀ r ∈ l, ∃ s ∈ cells, Pays source rs s r := by
  obtain ⟨g,one,_⟩ := network e first_ok
  obtain ⟨h,two,_⟩ := network e last_ok
  have i : (48727 : Int) ∈ row 49219 := by decide +kernel
  have j : (48727 : Int) ∈ row 49494 := by decide +kernel
  obtain ⟨a,ma,b,mb,ne,oa,ob,⟨s,ea,_⟩,other⟩ :=
    extra_column (i := 49219) (j := 49494) (y := 48727) two.covers List.mem_cons_self
      i j (by decide) (· ∈ g) (no_exit one) (before one)
  have new : (a :: b :: g).Nodup :=
    List.nodup_cons.mpr ⟨fun m => (List.mem_cons.mp m).elim ne oa,List.nodup_cons.mpr ⟨ob,one.distinct⟩⟩
  have all : ∀ x ∈ a :: b :: g, ∃ r, supply rs x r := by
    intro x m
    rcases List.mem_cons.mp m with rfl|m
    · exact fourth two ma (by rw [ea]; trivial)
    rcases List.mem_cons.mp m with rfl|m
    · apply fourth two mb
      rcases other with ⟨t,rfl,_⟩|⟨u,v,rfl,active,_⟩
      · trivial
      exact active
    exact first_three one m
  obtain ⟨l,nd,len,paid⟩ := choose_rules new all
  have := nine one.covers
  simp only [List.length_cons] at len
  exact ⟨l,nd,by omega,paid⟩

/-- 从十一条中至多扣掉九个保留位置。 -/
theorem certified {pick : Nat → Clause Int B} (e : Exact rs source Replay.consistent hidden)
    (only : Link.Only rs kept pick 2 menu) : Link.Entry rs kept 2 2 := by
  obtain ⟨l,nd,len,paid⟩ := eleven e
  refine ⟨⟨cells,l,credits.map pick,2⟩,⟨nd,paid,?_,?_⟩,rfl,rfl⟩
  · intro r hr m
    obtain ⟨s,hs,p⟩ := paid r hr
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hs
    obtain ⟨k,hk,eq⟩ := only j r m s hj p
    refine List.mem_map.mpr ⟨k,?_,eq⟩
    simp only [menu,List.getElem?_replicate] at hk
    split at hk
    · exact hk
    simp at hk
  change 2 + (credits.map pick).length ≤ l.length
  rw [List.length_map]
  exact len

end MedicalHarness.Unified.LayerCosts.Six
