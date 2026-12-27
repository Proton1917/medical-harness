import MedicalHarness.Unified.Core
import MedicalHarness.Unified.HistoryCertificate


namespace MedicalHarness.Unified.OnlineHistory

variable {I A Q R : Type}

/-- 读数可按所问的门选择，更新函数只读现态和新一诊。两项都只在约定的输入域上要求。
    资料未见不当作该门的一个回答，未记录的热汗则仍是输入符号。 -/
theorem online_iff [Nonempty Q] [Nonempty R]
    (ask : I → List A → Prop) (follow : List A → A → Prop)
    (code : List A → Q) (answer : I → List A → R) :
    ((∃ read : I × Q → R, ∀ i h, ask i h → read (i, code h) = answer i h) ∧
      ∃ step : Q × A → Q, ∀ h a, follow h a → step (code h,a) = code (h ++ [a])) ↔
    ((∀ i h k, ask i h → ask i k → code h = code k → answer i h = answer i k) ∧
      ∀ h k a, follow h a → follow k a → code h = code k → code (h ++ [a]) = code (k ++ [a])) := by
  constructor
  · rintro ⟨⟨read,r⟩,⟨step,s⟩⟩
    constructor
    · intro i h k x y same
      rw [← r i h x,← r i k y,same]
    · intro h k a x y same
      rw [← s h a x,← s k a y,same]
  · rintro ⟨r,s⟩
    constructor
    · have e := Core.recover_iff (fun x : I × List A => ask x.1 x.2)
        (fun x => (x.1,code x.2)) (fun x => answer x.1 x.2)
      have d : Core.Determines (fun x : I × List A => ask x.1 x.2)
          (fun x => (x.1,code x.2)) (fun x => answer x.1 x.2) := by
        rintro ⟨i,h⟩ ⟨j,k⟩ x y eq
        obtain ⟨rfl,he⟩ := Prod.mk.inj eq
        exact r _ _ _ x y he
      obtain ⟨read,h⟩ := e.mpr d
      exact ⟨read,fun i k => h (i,k)⟩
    · have e := Core.recover_iff (fun x : List A × A => follow x.1 x.2)
        (fun x => (code x.1,x.2)) (fun x => code (x.1 ++ [x.2]))
      have d : Core.Determines (fun x : List A × A => follow x.1 x.2)
          (fun x => (code x.1,x.2)) (fun x => code (x.1 ++ [x.2])) := by
        rintro ⟨h,a⟩ ⟨k,b⟩ x y eq
        obtain ⟨he,rfl⟩ := Prod.mk.inj eq
        exact s _ _ _ x y he
      obtain ⟨step,h⟩ := e.mpr d
      exact ⟨step,fun k a => h (k,a)⟩

/-- 每个实际转移只查一步即可。取 past 为空，便由同一初态逐诊得到所有合法前缀的编码。 -/
theorem replay (follow : List A → A → Prop) (code : List A → Q) (step : Q × A → Q)
    (edge : ∀ h a, follow h a → step (code h,a) = code (h ++ [a]))
    (past future : List A)
    (path : ∀ u a v, future = u ++ a :: v → follow (past ++ u) a) :
    future.foldl (fun q a => step (q,a)) (code past) = code (past ++ future) := by
  induction future generalizing past with
  | nil => simp
  | cons a l ih =>
    have first : follow past a := by simpa using path [] a l rfl
    rw [List.foldl_cons,edge past a first]
    have rest : ∀ u b v, l = u ++ b :: v → follow ((past ++ [a]) ++ u) b := by
      intro u b v eq
      simpa [List.append_assoc] using path (a :: u) b v (by rw [eq]; rfl)
    simpa [List.append_assoc] using ih (past ++ [a]) rest

end MedicalHarness.Unified.OnlineHistory

namespace MedicalHarness.Unified.OnlineHistory
open Core

section
variable {I V A X B Q R : Type}

/-- V 可以只列实际见过的顶点。输入与顶点给定后，仅在有边处要求更新正确。
    病史图取 next h a = h ++ [a]。 -/
theorem step_iff [Nonempty Q] (follow : V → A → Prop) (next : V → A → V) (code : V → Q) :
    (∃ step : Q × A → Q, ∀ h a, follow h a → step (code h,a) = code (next h a)) ↔
    ∀ h k a, follow h a → follow k a → code h = code k → code (next h a) = code (next k a) := by
  have e := recover_iff (fun x : V × A => follow x.1 x.2)
    (fun x => (code x.1,x.2)) (fun x => code (next x.1 x.2))
  simp only [Determines,Prod.forall,Prod.mk.injEq] at e
  rw [e]
  constructor
  · exact fun ok h k a u v eq => ok h a k a u v ⟨eq,rfl⟩
  · rintro ok h a k b u v ⟨eq,rfl⟩
    exact ok h k a u v eq

/-- 希望一次合并全部静态相容对时，除传递性外，还要验证同一输入下
    两边都有边时仍然相容。只问最少码数时，不要求合并全部相容对。 -/
theorem coarsest_online_iff (T : I → X → Prop) (p : X → V) (q : X → B)
    (follow : V → A → Prop) (next : V → A → V) :
    (∃ code : V → V → Prop, (∀ i, Keeps (T i) p q code) ∧
      (∀ h k, compatible T p q h k → code h = code k) ∧
      ∃ step : (V → Prop) × A → (V → Prop),
        ∀ h a, follow h a → step (code h,a) = code (next h a)) ↔
    (∀ h k l, compatible T p q h k → compatible T p q k l → compatible T p q h l) ∧
    ∀ h k a, follow h a → follow k a → compatible T p q h k →
      compatible T p q (next h a) (next k a) := by
  constructor
  · rintro ⟨code,keep,merge,step⟩
    refine ⟨(coarsest_iff T p q).mp ⟨code,keep,merge⟩,?_⟩
    intro h k a u v same
    exact (family_iff T p q code).mp keep _ _
      ((step_iff follow next code).mp step h k a u v (merge h k same))
  · rintro ⟨tr,closed⟩
    obtain ⟨code,keep,merge⟩ := (coarsest_iff T p q).mpr tr
    refine ⟨code,keep,merge,(step_iff follow next code).mpr ?_⟩
    intro h k a u v eq
    exact merge _ _ (closed h k a u v ((family_iff T p q code).mp keep h k eq))

/-- 查询按所问门和断接方式解码。更新只看当前码和下一诊的可见读数。 -/
def Online (T : I → X → Prop) (p : X → List A) (q : X → B)
    (follow : List A → A → Prop) (code : List A → Q) :=
  (∃ read : I × Q → B → Prop, ∀ i h, image (T i) p h →
    read (i,code h) = answers (T i) p q h) ∧
  ∃ step : Q × A → Q, ∀ h a, follow h a → step (code h,a) = code (h ++ [a])

theorem family_online_iff [Nonempty Q] (T : I → X → Prop) (p : X → List A) (q : X → B)
    (follow : List A → A → Prop) (code : List A → Q) :
    Online T p q follow code ↔ (∀ i, Keeps (T i) p q code) ∧
      ∀ h k a, follow h a → follow k a → code h = code k → code (h ++ [a]) = code (k ++ [a]) := by
  unfold Online
  rw [online_iff (fun i => image (T i) p) follow code (fun i => answers (T i) p q)]
  simp only [context_iff,Determines]

/-- 在各门的已见前缀内核对答案，再跨所有门核对转移。门只出现在前一项。 -/
def verify [BEq A] [BEq Q] [BEq R] (gates : List I) (seen : I → List (List A))
    (edges : List (List A × A)) (signature : I → List A → R) (code : List A → Q) : Bool :=
  (gates.all fun i => (seen i).all fun h => (seen i).all fun k =>
    code h != code k || signature i h == signature i k) &&
  (edges.all fun x => edges.all fun y =>
    x.2 != y.2 || code x.1 != code y.1 || code (x.1 ++ [x.2]) == code (y.1 ++ [y.2]))

/-- 证书的前提是完整列出门、已见前缀和合法边，签名相等恰当完整回答相等。
    所有逐对检查通过，当且仅当存在分门解码和同一套不读门名的更新函数。 -/
theorem verify_iff [BEq A] [LawfulBEq A] [BEq Q] [LawfulBEq Q] [Nonempty Q]
    [BEq R] [LawfulBEq R] (T : I → X → Prop) (p : X → List A) (q : X → B)
    (follow : List A → A → Prop) (code : List A → Q) (gates : List I) (seen : I → List (List A))
    (edges : List (List A × A)) (signature : I → List A → R)
    (full : ∀ i, i ∈ gates) (nodes : ∀ i h, h ∈ seen i ↔ image (T i) p h)
    (arcs : ∀ h a, (h,a) ∈ edges ↔ follow h a)
    (faithful : ∀ i h k, image (T i) p h → image (T i) p k →
      (signature i h = signature i k ↔ answers (T i) p q h = answers (T i) p q k)) :
    verify gates seen edges signature code ↔ Online T p q follow code := by
  rw [family_online_iff,family_iff]
  simp only [verify,Bool.and_eq_true,List.all_eq_true,Prod.forall,Bool.or_eq_true,
    bne_iff_ne,beq_iff_eq,nodes,arcs]
  constructor
  · rintro ⟨read,step⟩
    constructor
    · intro h k eq i u v
      exact (faithful i h k u v).mp ((read i (full i) h u k v).resolve_left (fun n => n eq))
    intro h k a u v eq
    exact (step h a u k a v).resolve_left (fun n => n.elim (fun f => f rfl) (fun f => f eq))
  · rintro ⟨read,step⟩
    constructor
    · intro i _ h u k v
      by_cases eq : code h = code k
      · exact .inr ((faithful i h k u v).mpr (read h k eq i u v))
      exact .inl eq
    intro h a u k b v
    by_cases input : a = b
    · subst b
      by_cases eq : code h = code k
      · exact .inr (step h k a u v eq)
      exact .inl (.inr eq)
    exact .inl (.inl input)

end

namespace TwoBooks
open CaseSeries Progression Progression.Evidence

/-- 先在原案内取病史，续答只取同案剩余各诊。空后缀和没有任何后缀分开。 -/
def rows (d : Book) (x : List Report × List Report) := x.2 ∈ tails d x.1

theorem seen_iff (d : Book) (h : List Report) :
    image (rows d) Prod.fst h ↔ tails d h ≠ [] := by
  constructor
  · rintro ⟨⟨a,u⟩,p,rfl⟩ e
    exact List.ne_nil_of_mem p e
  · intro live
    obtain ⟨u,m⟩ := List.exists_mem_of_ne_nil _ live
    exact ⟨(h,u),m,rfl⟩

theorem answer_iff (d : Book) (h u : List Report) :
    answers (rows d) Prod.fst Prod.snd h u ↔ u ∈ tails d h :=
  ⟨by rintro ⟨⟨_,_⟩,p,rfl,rfl⟩; exact p, fun h' => ⟨(h,u),h',rfl,rfl⟩⟩

/-- 同码时若完整后缀的相对次数相同，出现过的后缀集合也相同。 -/
theorem support_kept {Q : Type} {code : List Report → Q} {d : Book}
    (weighted : ∀ h k, tails d h ≠ [] → tails d k ≠ [] → code h = code k →
      proportional (rate d h) (rate d k)) :
    Keeps (rows d) Prod.fst Prod.snd code := by
  apply (context_iff _ _ _ _).mpr
  intro h k u v eq
  have same := weighted h k ((seen_iff _ _).mp u) ((seen_iff _ _).mp v) eq
  funext x
  apply propext
  rw [answer_iff,answer_iff,←List.count_pos_iff,←List.count_pos_iff,
    Nat.pos_iff_ne_zero,Nat.pos_iff_ne_zero]
  exact not_congr (support same x)

def differs (d : Book) (h k : List Report) : Bool :=
  let a := tails d h
  let b := tails d k
  !a.isEmpty && !b.isEmpty && (a.any (fun x => !b.contains x) || b.any (fun x => !a.contains x))

private theorem forced {Q : Type} {code : List Report → Q} {d : Book} {h k : List Report}
    (keep : Keeps (rows d) Prod.fst Prod.snd code) (diff : differs d h k) : code h ≠ code k := by
  simp only [differs,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    List.isEmpty_iff,List.any_eq_true,←Bool.not_eq_true,List.contains_iff_mem] at diff
  obtain ⟨⟨a,b⟩,bad⟩ := diff
  intro eq
  have same := (context_iff _ _ _ _).mp keep h k ((seen_iff _ _).mpr a) ((seen_iff _ _).mpr b) eq
  have iff (u) : u ∈ tails d h ↔ u ∈ tails d k := by
    rw [←answer_iff,←answer_iff,same]
  rcases bad with ⟨u,m,n⟩|⟨u,m,n⟩
  · exact n ((iff u).mp m)
  exact n ((iff u).mpr m)

/-- 张聿青卷一〈風溫〉的原段号。段号只定位见证，编码只读历诊热汗。 -/
def history (n : Nat) :=
  let part := (zhang.find? fun l => l.any fun r => r.1.2 == n).getD []
  (part.filter fun r => r.1.2 ≤ n).map Prod.snd

def references : Book :=
  [] :: [2,4,6,8,16,18,20,22,24,26,28,30,32,34,36,38,40,42,45,47,57,63,70,78,88,95,130,132,
    134,136].map history

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem clique :
    references.length = 31 ∧
    (∀ h ∈ references, tails (plain zhang) h ≠ []) ∧
    references.Pairwise (fun h k => differs (plain zhang) h k || differs (plain wang) h k) := by
  decide +kernel

/-- 张、王两门已见病史上的任何保真编码，单在这组参照上就需要至少 31 个码。
    允许其他门有任意断接，也允许另加逐诊更新要求。 -/
theorem lower {Q : Type} (code : List Report → Q)
    (z : Keeps (rows (plain zhang)) Prod.fst Prod.snd code)
    (w : Keeps (rows (plain wang)) Prod.fst Prod.snd code)
    (bank : List Q) (full : ∀ h, tails (plain zhang) h ≠ [] → code h ∈ bank) :
    31 ≤ bank.length := by
  obtain ⟨len,live,split⟩ := clique
  have nd : (references.map code).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    exact split.imp (fun hit => (Bool.or_eq_true _ _ |>.mp hit).elim (forced z) (forced w))
  rw [←len,←List.length_map (f := code)]
  apply HistoryCertificate.count_distinct _ _ nd
  intro q hq
  obtain ⟨h,m,rfl⟩ := List.mem_map.mp hq
  exact full _ (live h m)

end TwoBooks
end MedicalHarness.Unified.OnlineHistory

/-! 逐诊更新的 31 码构造。全表共用同一初态和输入表，查询才读门名与断接方式。 -/
namespace MedicalHarness.Unified.OnlineHistory.Witness
open CaseSeries Progression Progression.Evidence

/-- 各列依次是 pp、pm、px、mp、mx、xp、xm、xx。未用的格子统一补到初态。
    mm 未在原表出现，也补到初态。 -/
def table : List (List (Fin 31)) := [
  [1,2,3,0,1,4,2,5], [6,0,4,0,7,7,0,7], [8,9,0,0,0,0,0,9], [8,0,8,0,8,0,8,8],
  [0,0,0,0,0,8,0,6], [0,0,0,8,7,10,0,11], [0,0,10,0,0,14,9,14], [0,0,0,0,15,0,0,12],
  [0,0,0,0,0,0,0,13], [0,0,0,8,0,0,13,2], [0,0,0,0,0,3,0,8], [0,0,16,0,0,0,0,17],
  [0,0,13,0,0,0,0,18], [0,0,19,0,0,0,0,19], [0,0,0,17,0,20,0,21], [0,0,0,0,0,18,0,16],
  [20,0,0,0,0,0,0,22], [0,0,0,0,0,0,0,23], [0,0,20,0,0,0,0,17], [0,0,0,0,0,0,0,24],
  [0,0,22,0,0,0,0,0], [0,0,0,0,0,0,0,25], [0,0,0,0,0,0,0,26], [0,0,0,0,27,0,0,27],
  [0,0,0,0,0,0,0,28], [0,0,0,0,0,0,0,29], [0,0,0,0,0,14,0,27], [0,0,16,0,7,0,0,20],
  [0,0,0,0,0,0,0,30], [0,0,0,0,0,0,0,15], [0,0,0,0,0,0,0,21]]

def column : Report → Nat
  | (some true,some true) => 0
  | (some true,some false) => 1
  | (some true,none) => 2
  | (some false,some true) => 3
  | (some false,none) => 4
  | (none,some true) => 5
  | (none,some false) => 6
  | (none,none) => 7
  | (some false,some false) => 8

def update (q : Fin 31) (a : Report) : Fin 31 :=
  ((table[q.val]?.getD [])[column a]?).getD 0

def code (h : List Report) := h.foldl update 0

/-- 掩码的七位从低到高依次在吴氏〈傷寒〉第 9、11、14、49、65、78、92 段后切开。 -/
def cuts (mask : Fin 128) :=
  ([9,11,14,49,65,78,92] : List Nat).zipIdx.filterMap fun r =>
    if mask.val.testBit r.2 then some r.1 else none

def splitAfter (cut : List Nat) (past : List Report) : List Row → Book
  | [] => if past.isEmpty then [] else [past.reverse]
  | (address,r)::xs =>
      if cut.contains address.2 then (r::past).reverse :: splitAfter cut [] xs
      else splitAfter cut (r::past) xs

abbrev Gate := Fin 3 ⊕ Fin 128

def book : Gate → Book
  | .inl 0 => plain zhang
  | .inl 1 => plain wang
  | .inl _ => plain wind
  | .inr n => cold.flatMap (splitAfter (cuts n) [])

def prefixes (d : Book) : Book :=
  HistoryCertificate.uniq (d.flatMap fun s => (List.range (s.length + 1)).map (s.take ·))

/-- 同门同码的已见前缀逐对检查完整后缀的相对次数，空后缀也参与。 -/
def check (d : Book) : Bool :=
  let rows := (prefixes d).map fun h => (code h,tails d h)
  rows.all fun x => rows.all fun y => x.1 != y.1 ||
    (x.2 ++ y.2).all fun u => x.2.count u * y.2.length == y.2.count u * x.2.length

private theorem covered {d : Book} {h : List Report} (live : tails d h ≠ []) :
    h ∈ prefixes d := by
  obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil _ live
  obtain ⟨s,hs,w⟩ := List.mem_filterMap.mp hu
  have pre : h <+: s := by
    apply List.isPrefixOf_iff_prefix.mp
    by_cases ok : h.isPrefixOf s
    · exact ok
    simp [ok] at w
  apply (HistoryCertificate.mem_uniq _).mpr
  exact List.mem_flatMap.mpr ⟨s,hs,List.mem_map.mpr
    ⟨h.length,List.mem_range.mpr (Nat.lt_succ_of_le pre.length_le),
      (List.prefix_iff_eq_take.mp pre).symm⟩⟩

private theorem sound {d : Book} (ok : check d) (h k : List Report)
    (u : tails d h ≠ []) (v : tails d k ≠ []) (eq : code h = code k) :
    proportional (rate d h) (rate d k) := by
  unfold check at ok
  have pair := List.all_eq_true.mp
    (List.all_eq_true.mp ok _ (List.mem_map.mpr ⟨h,covered u,rfl⟩)) _
    (List.mem_map.mpr ⟨k,covered v,rfl⟩)
  simp only [Bool.or_eq_true,bne_iff_ne,List.all_eq_true,beq_iff_eq] at pair
  have compare := pair.resolve_left (fun n => n eq)
  refine ⟨(tails d k).length,(tails d h).length,List.length_pos_iff.mpr v,
    List.length_pos_iff.mpr u,?_⟩
  intro x
  unfold rate
  by_cases present : x ∈ tails d h ++ tails d k
  · rw [Nat.mul_comm,Nat.mul_comm (tails d h).length]
    exact compare x present
  have a : x ∉ tails d h := fun m => present (List.mem_append.mpr (.inl m))
  have b : x ∉ tails d k := fun m => present (List.mem_append.mpr (.inr m))
  simp [List.count_eq_zero.mpr a,List.count_eq_zero.mpr b]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked : (∀ i : Fin 3, check (book (.inl i))) ∧
    (∀ i : Fin 128, check (book (.inr i))) := by
  decide +kernel

/-- 无须给定前缀长度上限。每个有后缀的前缀都在证书内。 -/
theorem rates (i : Gate) (h k : List Report) (u : tails (book i) h ≠ [])
    (v : tails (book i) k ≠ []) (eq : code h = code k) :
    proportional (rate (book i) h) (rate (book i) k) := by
  apply sound _ h k u v eq
  cases i with
  | inl i => exact checked.1 i
  | inr i => exact checked.2 i

/-- 一套 31 码更新表可供全部读法共用。反向即使只要求静态保留后缀集合，
    也不能把码数减到 31 以下。 -/
theorem minimum :
    Online (fun i => TwoBooks.rows (book i)) Prod.fst Prod.snd (fun _ _ => True) code ∧
    ∀ n, ∀ k : List Report → Fin n,
      (∀ i, Core.Keeps (TwoBooks.rows (book i)) Prod.fst Prod.snd k) → 31 ≤ n := by
  constructor
  · apply (family_online_iff _ _ _ _ _).mpr
    refine ⟨fun i => TwoBooks.support_kept (rates i),?_⟩
    intro h k a _ _ eq
    change h.foldl update 0 = k.foldl update 0 at eq
    simp only [code,List.foldl_append,List.foldl_cons,List.foldl_nil,eq]
  intro n k keep
  simpa using TwoBooks.lower k (keep (.inl 0)) (keep (.inl 1)) (List.finRange n)
    (fun _ _ => List.mem_finRange _)

end MedicalHarness.Unified.OnlineHistory.Witness
