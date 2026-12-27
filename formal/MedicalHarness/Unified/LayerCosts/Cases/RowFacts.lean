import MedicalHarness.Unified.LayerCosts.ScopeCases

namespace MedicalHarness.Unified.LayerCosts.Eleven
open Global Global.Joint Scope.Finite

structure Data where
  d : Terms
  a : Int
  h : Int
  k : Int

def Data.m (v : Data) : Terms := v.a :: v.h :: v.k :: v.d

/-- 每行依次列背景、入口、第一后件、第二后件。注记为两条原律的编号。 -/
private def rows : List Data := [
  ⟨[27664,33836,35971],23872,33854,35114⟩,          -- 25186、25188
  ⟨[38031,38492,38493,38494],38497,33854,35114⟩,   -- 27114、27116
  ⟨[3289,16562,35863],38066,34667,35114⟩,           -- 27331、27332
  ⟨[35523,35651,53140],38285,38278,53420⟩,          -- 38586、38590
  ⟨[2503,33785],26887,12779,38162⟩,                 -- 28615、28616
  ⟨[33836,36207,38619],6933,38622,38162⟩,           -- 27213、27214
  ⟨[1469],38623,40696,38162⟩,                       -- 31435、31437
  ⟨[1469],38624,40696,38162⟩,                       -- 31436、31438
  ⟨[-24082,2503,38489,38503],38504,38498,38162⟩,   -- 27120、27121
  ⟨[2503,34810,35651],40306,38318,38162⟩]           -- 28605、33511

def row (i : Fin 10) : Data := rows[i.val]'i.isLt

private def direct (xs : Terms) (x : Int) :=
  laws.any fun r => r.gives == some x && subset r.needs xs

private theorem direct_ok {xs : Terms} {x : Int} (h : direct xs x)
    {u : Int → Prop} (ok : source u) (yes : contains u xs) : u x := by
  obtain ⟨r,hr,test⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true,beq_iff_eq,subset,List.all_eq_true,List.contains_iff_mem] at test
  obtain ⟨y,e,hy⟩ := ok.2 r hr (fun i hi => yes i (test.2 i hi))
  exact Option.some.inj (e.symm.trans test.1) ▸ hy

private def verifyRow (v : Data) :=
  model laws v.m && model laws (v.h :: v.d) && model laws (v.k :: v.d) &&
  !(v.h :: v.d).contains v.k && !(v.k :: v.d).contains v.h &&
  direct (v.a :: v.d) v.h && direct (v.a :: v.d) v.k

set_option maxHeartbeats 3000000 in
private theorem checked : rows.all verifyRow = true := by decide +kernel

/-- 任意满足原表的解释取背景及入口时，两条原律都能触发。
    去掉入口后只取其中任一项，各自仍有完整原表模型。 -/
theorem row_ok (i : Fin 10) :
    Strong.Row source (row i).d (row i).a (row i).h (row i).k (val (row i).m) := by
  have h := List.all_eq_true.mp checked (row i) (List.getElem_mem i.isLt)
  simp only [verifyRow,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,
    List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨⟨⟨all,left⟩,right⟩,nk⟩,nh⟩,fh⟩,fk⟩ := h
  refine ⟨model_ok all,?_,List.mem_cons_self,?_,?_,?_⟩
  · exact fun _ y => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ y))
  · intro u ok base input
    have yes : contains u ((row i).a :: (row i).d) :=
      fun _ hx => (List.mem_cons.mp hx).elim (fun e => e.symm ▸ input) (base _)
    exact ⟨direct_ok fh ok yes,direct_ok fk ok yes⟩
  · exact ⟨_,model_ok left,fun _ y => List.mem_cons_of_mem _ y,List.mem_cons_self,nk⟩
  · exact ⟨_,model_ok right,fun _ y => List.mem_cons_of_mem _ y,List.mem_cons_self,nh⟩

end MedicalHarness.Unified.LayerCosts.Eleven
