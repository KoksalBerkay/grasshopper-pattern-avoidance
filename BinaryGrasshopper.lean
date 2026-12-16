import Std

/-!
A two-symbol answer to Problem 23 of Dębski, Pastwa and Węsek,
"Grasshopper Avoidance of Patterns" (2016), DOI 10.37236/6210.

There is one binary text of every requested finite length, for each fixed
long-enough pattern. The text may depend on the pattern. All indices are
zero-based. This development needs only Lean 4's bundled standard library.
-/

namespace BinaryGrasshopper

abbrev Token := Bool × Bool

def alphabet : List Token := [(false,false),(false,true),(true,false),(true,true)]

private theorem mem_alphabet (a : Token) : a ∈ alphabet := by
  obtain ⟨x,y⟩ := a
  cases x <;> cases y <;> decide

def prependAll (xs : List (List Token)) : List (List Token) :=
  alphabet.flatMap (fun x => xs.map (List.cons x))

@[simp] theorem length_prependAll (xs : List (List Token)) :
    (prependAll xs).length = 4 * xs.length := by
  simp [prependAll,alphabet,List.flatMap_cons]
  omega

@[simp] theorem mem_prependAll {w : List Token} {xs : List (List Token)} :
    w ∈ prependAll xs ↔ ∃ a t, t ∈ xs ∧ w = a::t := by
  constructor
  · intro hm
    obtain ⟨a,_,hm⟩ := List.mem_flatMap.mp hm
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hm
    exact ⟨a,t,ht,rfl⟩
  · rintro ⟨a,t,ht,rfl⟩
    exact List.mem_flatMap.mpr ⟨a,mem_alphabet a,List.mem_map.mpr ⟨t,ht,rfl⟩⟩

private theorem nodup_prependAll (xs : List (List Token)) (h : xs.Nodup) :
    (prependAll xs).Nodup := by
  have hm := fun (x : Token) => List.pairwise_map.mpr
    (h.imp (fun ne eq => ne (List.cons.inj eq).2) : List.Pairwise (fun a b => x::a ≠ x::b) xs)
  unfold prependAll alphabet
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  change List.Pairwise (· ≠ ·) _
  simp only [List.pairwise_append]
  refine ⟨hm _, ⟨hm _, ⟨hm _,hm _,?_⟩,?_⟩,?_⟩ <;>
    intro x hx y hy e <;> subst y <;>
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hx <;>
    simp [List.mem_append,List.mem_map,List.cons.injEq,Prod.mk.injEq] at hy

private theorem nodup_length_subset {α : Type} [DecidableEq α] {xs ys : List α}
    (hn : xs.Nodup) (hs : xs ⊆ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hn
    have ha := hs (List.mem_cons_self)
    have hsub : t ⊆ ys.erase a := fun x hx =>
      (List.mem_erase_of_ne (show x ≠ a from fun h => hn.1 (h ▸ hx))).mpr
        (hs (List.mem_cons_of_mem _ hx))
    have hh := ih hn.2 hsub
    rw [List.length_erase_of_mem ha] at hh
    have hpos : 0 < ys.length := List.length_pos_iff.mpr (fun z => by rw [z] at ha; exact List.not_mem_nil ha)
    simp only [List.length_cons]; omega

/-- A forbidden factor is described by a nonempty code at least four times shorter. -/
def Forbidden (decode : List Token → List Token) (c v : List Token) : Prop :=
  c ≠ [] ∧ v = decode c ∧ 4*c.length ≤ v.length

def Good (decode : List Token → List Token) (w : List Token) : Prop :=
  ∀ c v l r, Forbidden decode c v → w ≠ l ++ v ++ r

private theorem good_suffix {decode : List Token → List Token} {u v : List Token}
    (h : Good decode (u ++ v)) : Good decode v := by
  intro c t l r hc hv
  apply h c t (u++l) r hc
  simp [hv,List.append_assoc]

noncomputable def goodWords (decode : List Token → List Token) : Nat → List (List Token)
  | 0 => [[]]
  | n+1 => (prependAll (goodWords decode n)).filter (fun w => @decide (Good decode w) (Classical.propDecidable _))

private theorem mem_goodWords {decode : List Token → List Token} {n : Nat} {w : List Token} :
    w ∈ goodWords decode n ↔ w.length = n ∧ Good decode w := by
  induction n generalizing w with
  | zero =>
    simp only [goodWords,List.mem_singleton,List.length_eq_zero_iff]
    refine ⟨?_,And.left⟩
    rintro rfl
    refine ⟨rfl,fun c v l r hc he => ?_⟩
    have hl := congrArg List.length he
    have hc' := List.length_pos_iff.mpr hc.1
    have hh := hc.2.2
    simp at hl
    omega
  | succ n ih =>
    classical
    rw [goodWords,List.mem_filter,mem_prependAll]
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨⟨a,t,ht,rfl⟩,h⟩
      exact ⟨by simp [(ih.mp ht).1],h⟩
    · rintro ⟨hn,h⟩
      cases w with
      | nil => simp at hn
      | cons a t =>
        exact ⟨⟨a,t,ih.mpr ⟨by simpa using hn,good_suffix (u := [a]) h⟩,rfl⟩,h⟩

private theorem nodup_goodWords (decode : List Token → List Token) (n : Nat) :
    (goodWords decode n).Nodup := by
  induction n with
  | zero => simp [goodWords]
  | succ n ih => exact List.Nodup.sublist List.filter_sublist (nodup_prependAll _ ih)

noncomputable def g (decode : List Token → List Token) (n : Nat) : Nat :=
  (goodWords decode n).length

private def badSlice (decode : List Token → List Token)
    (queue : Nat → List (List Token)) (N : Nat) (code : List Token) : List (List Token) :=
  let v := decode code
  if code ≠ [] ∧ 4*code.length ≤ v.length ∧ v.length ≤ N then
    (queue (N-v.length)).map (fun r => v ++ r)
  else []

/-- A listing (possibly with duplicates) of newly lost words, below one code prefix. -/
private def badTree (decode : List Token → List Token)
    (queue : Nat → List (List Token)) (N : Nat) : Nat → List Token → List (List Token)
  | 0, c => badSlice decode queue N c
  | fuel+1, c => badSlice decode queue N c ++
       alphabet.flatMap (fun a => badTree decode queue N fuel (c ++ [a]))

/-- The nonempty code prefixes begin at one of four one-letter codes. -/
private def badRoot (decode : List Token → List Token)
    (queue : Nat → List (List Token)) (N : Nat) : List (List Token) :=
  alphabet.flatMap (fun a => badTree decode queue N N [a])

private theorem badSlice_mem {decode : List Token → List Token}
    {queue : Nat → List (List Token)} {N : Nat} {code v r : List Token}
    (h : Forbidden decode code v) (hv : v.length ≤ N)
    (hr : r ∈ queue (N-v.length)) : v++r ∈ badSlice decode queue N code := by
  unfold badSlice
  have e := h.2.1
  subst v
  rw [ite_eq_left ⟨h.1,h.2.2,hv⟩]
  exact List.mem_map.mpr ⟨r,hr,rfl⟩

private theorem badTree_mem {decode : List Token → List Token}
    {queue : Nat → List (List Token)} {N fuel : Nat} {pre extra v r : List Token}
    (hd : extra.length ≤ fuel) (h : Forbidden decode (pre++extra) v) (hv : v.length ≤ N)
    (hr : r ∈ queue (N-v.length)) :
    v++r ∈ badTree decode queue N fuel pre := by
  induction fuel generalizing pre extra with
  | zero =>
    have e : extra = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst extra; simp only [List.append_nil] at h
    exact badSlice_mem h hv hr
  | succ fuel ih =>
    rw [badTree,List.mem_append]
    cases extra with
    | nil =>
      simp only [List.append_nil] at h
      exact .inl (badSlice_mem h hv hr)
    | cons a t =>
      refine .inr (List.mem_flatMap.mpr ⟨a,mem_alphabet _,?_⟩)
      exact ih (pre := pre++[a]) (extra := t) (by simp at hd; omega)
        (by simpa [List.append_assoc] using h)

private theorem badRoot_mem {decode : List Token → List Token}
    {queue : Nat → List (List Token)} {N : Nat} {code v r : List Token}
    (h : Forbidden decode code v) (hv : v.length ≤ N)
    (hr : r ∈ queue (N-v.length)) : v++r ∈ badRoot decode queue N := by
  obtain ⟨a,t,rfl⟩ := List.exists_cons_of_ne_nil h.1
  have hb := h.2.2
  simp only [List.length_cons] at hb
  exact List.mem_flatMap.mpr ⟨a,mem_alphabet _,badTree_mem (by omega) h hv hr⟩

private theorem filter_partition {α : Type} (p : α → Bool) (xs : List α) :
    (xs.filter p).length + (xs.filter (fun x => !(p x))).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a t ih =>
    simp only [List.filter_cons,List.length_cons]
    cases e : p a <;> simp <;> omega

private theorem longer_count {a : Nat → Nat} {n m : Nat}
    (step : ∀ i, i < n → 2*a i ≤ a (i+1)) (h : m ≤ n) :
    2^(n-m) * a m ≤ a n := by
  obtain ⟨d,rfl⟩ : ∃ d, n = m+d := ⟨n-m,by omega⟩
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp
  | succ d ih =>
    have hh := Nat.mul_le_mul_left 2 (ih (fun i hi => step i (by omega)) (by omega))
    have ht := step (m+d) (by omega)
    rw [Nat.pow_succ, Nat.mul_right_comm, Nat.mul_comm (_ * _)]
    exact Nat.le_trans hh ht

private theorem length_flatMap_four {α : Type} (f : Token → List α) (B : Nat)
    (h : ∀ a, (f a).length ≤ B) :
    (alphabet.flatMap f).length ≤ 4*B := by
  simp only [alphabet,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_append]
  have h0 := h (false,false)
  have h1 := h (false,true)
  have h2 := h (true,false)
  have h3 := h (true,true)
  omega

private theorem badTree_bound (decode : List Token → List Token) (N : Nat)
    (step : ∀ i, i + 1 < N → 2*g decode i ≤ g decode (i+1)) :
    ∀ fuel c,
      c ≠ [] →
      (badTree decode (goodWords decode) N fuel c).length ≤
        if 4*c.length ≤ N then 2*g decode (N-4*c.length) else 0 := by
  let G := g decode
  have move {a b : Nat} (hl : a ≤ b) (hu : b < N) : 2^(b-a)*G a ≤ G b :=
    longer_count (fun i hi => step i (by omega)) hl
  have slice (c : List Token) :
      (badSlice decode (goodWords decode) N c).length ≤
        if 4*c.length ≤ N then G (N-4*c.length) else 0 := by
    by_cases h : c ≠ [] ∧ 4*c.length ≤ (decode c).length ∧ (decode c).length ≤ N
    · simp only [badSlice,ite_eq_left h,List.length_map,ite_eq_left (show 4*c.length ≤ N by omega)]
      change G (N-(decode c).length) ≤ G (N-4*c.length)
      have hlen := List.length_pos_iff.mpr h.1
      have hh := move (a := N-(decode c).length) (b := N-4*c.length) (by omega) (by omega)
      exact Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)) hh
    · simp [badSlice,h]
  intro fuel
  induction fuel with
  | zero =>
    intro c cn
    rw [badTree]
    have hh := slice c
    by_cases h : 4*c.length ≤ N
    · rw [ite_eq_left h] at hh ⊢
      change _ ≤ 2*G _; omega
    · simpa [h] using hh
  | succ fuel ih =>
    intro c cn
    rw [badTree,List.length_append]
    specialize slice c
    by_cases h : 4*c.length ≤ N
    · rw [ite_eq_left h] at slice ⊢
      let S := G (N-4*c.length)
      have hl : 0 < c.length := List.length_pos_iff.mpr cn
      have hsum : (alphabet.flatMap (fun a =>
          badTree decode (goodWords decode) N fuel (c ++ [a]))).length ≤ S := by
        by_cases hc : 4*(c.length+1) ≤ N
        · let T := G (N-4*(c.length+1))
          have h4 : 16*T ≤ S := by
            have hh := move (a := N-4*(c.length+1)) (b := N-4*c.length) (by omega) (by omega)
            rw [show N - 4*c.length - (N - 4*(c.length+1)) = 4 by omega] at hh
            exact hh
          have hlocal (a : Token) : (badTree decode (goodWords decode) N fuel (c ++ [a])).length ≤ 2*T := by
            have hh := ih (c++[a]) (by simp)
            simpa [hc,T] using hh
          have hh := length_flatMap_four _ (2*T) hlocal
          omega
        · have hlocal (a : Token) : (badTree decode (goodWords decode) N fuel (c ++ [a])).length ≤ 0 := by
            have hh := ih (c++[a]) (by simp)
            simpa [hc] using hh
          have hh := length_flatMap_four _ 0 hlocal
          omega
      change _ ≤ S at slice
      change _ ≤ 2*S
      omega
    · rw [ite_eq_right h] at slice ⊢
      have hlocal (a : Token) : (badTree decode (goodWords decode) N fuel (c ++ [a])).length ≤ 0 := by
        have hn : ¬4*(c.length+1) ≤ N := by omega
        simpa [hn] using ih (c++[a]) (by simp)
      have hh := length_flatMap_four _ 0 hlocal
      omega

private theorem badRoot_bound (decode : List Token → List Token) (n : Nat)
    (step : ∀ i, i < n → 2*g decode i ≤ g decode (i+1)) :
    (badRoot decode (goodWords decode) (n+1)).length ≤ g decode n := by
  unfold badRoot
  have h := fun a => badTree_bound decode (n+1) (fun i h => step i (by omega)) (n+1) [a] (by simp)
  by_cases hn : 4 ≤ n+1
  · have hb := longer_count (a := g decode) (m := n+1-4) step (by omega)
    have h3 : 8*g decode (n+1-4) ≤ g decode n := by
      rwa [show n-(n+1-4) = 3 by omega] at hb
    have hu := length_flatMap_four _ (2*g decode (n+1-4)) (fun a => by simpa [hn] using h a)
    omega
  · have hu := length_flatMap_four _ 0 (fun a => by simpa [hn] using h a)
    omega

private theorem goodWords_growth' (decode : List Token → List Token) (n : Nat)
    (step : ∀ i, i < n → 2*g decode i ≤ g decode (i+1)) :
    2*g decode n ≤ g decode (n+1) := by
  classical
  let ws := prependAll (goodWords decode n)
  let p := fun w => @decide (Good decode w) (Classical.propDecidable _)
  let lost := ws.filter (fun w => !(p w))
  have sub : lost ⊆ badRoot decode (goodWords decode) (n+1) := by
    intro w hw
    have hw' := List.mem_filter.mp hw
    obtain ⟨a,t,ht,rfl⟩ := mem_prependAll.mp hw'.1
    have hn : ¬Good decode (a::t) := by simpa [p] using hw'.2
    have hx : ∃ c v l r, Forbidden decode c v ∧ a::t = l++v++r := by
      apply Classical.byContradiction
      intro hx
      apply hn
      intro c v l r hf he
      exact hx ⟨c,v,l,r,hf,he⟩
    obtain ⟨code,v,l,r,hf,he⟩ := hx
    cases l with
    | nil =>
      simp only [List.nil_append] at he
      have hlen := congrArg List.length he
      have ht' := mem_goodWords.mp ht
      simp only [List.length_cons,List.length_append] at hlen
      rw [he]
      apply badRoot_mem hf (by omega)
      apply mem_goodWords.mpr
      refine ⟨by omega,?_⟩
      have hl := List.length_pos_iff.mpr hf.1
      have hpos : v ≠ [] := List.length_pos_iff.mp (by have hb := hf.2.2; omega)
      obtain ⟨b,v',rfl⟩ := List.exists_cons_of_ne_nil hpos
      simp only [List.cons_append,List.cons.injEq] at he
      exact good_suffix (he.2 ▸ ht'.2)
    | cons b l =>
      simp only [List.cons_append,List.cons.injEq] at he
      exact False.elim ((mem_goodWords.mp ht).2 code v l r hf he.2)
  have hl := nodup_length_subset
    (List.Nodup.sublist List.filter_sublist (nodup_prependAll _ (nodup_goodWords decode n)))
      sub
  change lost.length ≤ _ at hl
  have hb := badRoot_bound decode n step
  have he := filter_partition p ws
  have hw : ws.length = 4*g decode n := length_prependAll _
  change g decode (n+1) + lost.length = ws.length at he
  omega

/-- At every length the family avoiding the specified factors at least doubles. -/
theorem goodWords_growth (decode : List Token → List Token) (n : Nat) :
    2*g decode n ≤ g decode (n+1) := by
  induction n using Nat.strongRecOn with
  | ind n ih => exact goodWords_growth' decode n ih

theorem exists_good (decode : List Token → List Token) (n : Nat) :
    ∃ w : List Token, w.length = n ∧ Good decode w := by
  have hp : 0 < g decode n := by
    induction n with
    | zero => exact Nat.zero_lt_one
    | succ n ih =>
      have := goodWords_growth decode n
      omega
  obtain ⟨a,t,he⟩ := List.exists_cons_of_ne_nil (List.length_pos_iff.mp hp)
  exact ⟨a,mem_goodWords.mp (he ▸ List.mem_cons_self)⟩

/-! ## Paths and marked positions -/

/-- Positive forward jumps, each at most j. -/
def Hops (j : Nat) : List Nat → Prop
  | [] => True
  | [_] => True
  | x::y::t => x < y ∧ y ≤ x+j ∧ Hops j (y::t)

theorem Hops.split {j : Nat} (u v : List Nat) (h : Hops j (u ++ v)) :
    Hops j u ∧ Hops j v := by
  induction u with
  | nil => exact ⟨by trivial, h⟩
  | cons a t ih =>
    cases t with
    | nil =>
      cases v with
      | nil => exact ⟨by trivial, by trivial⟩
      | cons b r => exact ⟨by trivial, h.2.2⟩
    | cons b r =>
      have g := ih h.2.2
      exact ⟨⟨h.1,h.2.1,g.1⟩, g.2⟩

private theorem hop_after (j a : Nat) (u : List Nat) (h : Hops j (a::u)) :
    ∀ x ∈ u, a < x := by
  induction u generalizing a with
  | nil => simp
  | cons b u ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact Nat.lt_trans h.1 (ih b h.2.2 _ hx)

private theorem Hops.pred {j : Nat} (p : List Nat) (h : Hops j p)
    (hp : ∀ i ∈ p, 0 < i) : Hops j (p.map Nat.pred) := by
  induction p with
  | nil => trivial
  | cons a p ih =>
    cases p with
    | nil => trivial
    | cons b p =>
      have a0 := hp a List.mem_cons_self
      have b0 := hp b (List.mem_cons_of_mem _ List.mem_cons_self)
      have hh := h.1
      have ht := h.2.1
      exact ⟨by simp only [Nat.pred_eq_sub_one]; omega,by simp only [Nat.pred_eq_sub_one]; omega,
        ih h.2.2 (fun i hi => hp _ (List.mem_cons_of_mem _ hi))⟩

def hits (m : List Bool) : Nat := m.countP id

/-- Zero-based indices with a true reading mark. -/
def positions : List Bool → List Nat
  | [] => []
  | false::t => (positions t).map Nat.succ
  | true::t => 0 :: (positions t).map Nat.succ

def select (text m : List Bool) : List Bool :=
  (text.zip m).filterMap (fun x => if x.2 then some x.1 else none)

private theorem select_cons_false (a : Bool) (t m : List Bool) :
    select (a::t) (false::m) = select t m := by simp [select,List.zip_cons_cons]

private theorem select_cons_true (a : Bool) (t m : List Bool) :
    select (a::t) (true::m) = a::select t m := by simp [select,List.zip_cons_cons]

@[simp] theorem length_positions (m : List Bool) : (positions m).length = hits m := by
  induction m with
  | nil => rfl
  | cons a t ih =>
    cases a <;> simp [positions,hits] at ih ⊢ <;> omega

private theorem positions_bound {m : List Bool} {i : Nat} (h : i ∈ positions m) :
    i < m.length := by
  induction m generalizing i with
  | nil => simp [positions] at h
  | cons a m ih =>
    cases a
    · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
      simpa using ih hk
    · rcases List.mem_cons.mp h with rfl | h
      · simp
      · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
        simpa using ih hk

private theorem positions_append (u v : List Bool) :
    positions (u++v) = positions u ++ (positions v).map (u.length+·) := by
  induction u with
  | nil => simp [positions]
  | cons a t ih =>
    have e : (positions v).map (Nat.succ ∘ (t.length+·)) =
        (positions v).map (fun x => (t.length+1)+x) := by
      apply List.map_congr_left
      intro i hi
      simp only [Function.comp_apply]; omega
    cases a <;> simp only [positions,List.cons_append,List.length_cons,ih,List.map_append,List.map_map,e]

private theorem read_empty (w : List Bool) :
    ∃ m : List Bool, m.length = w.length ∧ positions m = [] ∧ select w m = [] := by
  induction w with
  | nil => exact ⟨[],rfl,rfl,rfl⟩
  | cons a t ih =>
    obtain ⟨m,hm,mp,ms⟩ := ih
    exact ⟨false::m,by simpa using hm,by simp [positions,mp],by simpa [select_cons_false] using ms⟩

/-- The mask model includes every ordinary bounded-jump reading. -/
private theorem mask_of_path (j : Nat) (w : List Bool) (p : List Nat)
    (h : Hops j p) (hb : ∀ i ∈ p, i < w.length) :
    ∃ m : List Bool, m.length = w.length ∧ positions m = p ∧
        select w m = p.map (fun i => w[i]?.getD false) := by
  induction w generalizing p with
  | nil =>
    cases p with
    | nil => exact ⟨[],rfl,rfl,rfl⟩
    | cons a p =>
      have hh := hb a List.mem_cons_self
      simp at hh
  | cons a w ih =>
    cases p with
    | nil => exact read_empty _
    | cons i p =>
      cases i with
      | zero =>
        let q := p.map Nat.pred
        have hp : ∀ k ∈ p, 0 < k := hop_after j 0 p h
        have hh := (Hops.split [0] p h).2
        have hq : Hops j q := Hops.pred p hh hp
        have bq : ∀ i ∈ q, i < w.length := by
          intro i hi
          obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hi
          have h1 := hb k (List.mem_cons_of_mem _ hk)
          have h2 := hp k hk
          simp only [List.length_cons] at h1
          simp only [Nat.pred_eq_sub_one]
          omega
        obtain ⟨m,hm,mp,ms⟩ := ih q hq bq
        have recover : q.map Nat.succ = p := by
          unfold q
          rw [List.map_map]
          have he : List.map (Nat.succ ∘ Nat.pred) p = List.map id p := by
            apply List.map_congr_left
            intro k hk
            have := hp k hk
            simp only [Function.comp_apply,id_eq,Nat.pred_eq_sub_one]; omega
          simpa using he
        refine ⟨true::m,by simpa using hm,by simp [positions,mp,recover],?_⟩
        rw [select_cons_true,ms,← recover]
        simp
      | succ i =>
        let p' := i.succ::p
        let q := p'.map Nat.pred
        have hp : ∀ k ∈ p', 0 < k := by
          intro k hk
          rcases List.mem_cons.mp hk with rfl | hk
          · omega
          · have hh := hop_after j (i+1) p h k hk
            omega
        have hq : Hops j q := Hops.pred p' h hp
        have bq : ∀ i ∈ q, i < w.length := by
          intro i hi
          obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hi
          have h1 := hb k hk
          have h2 := hp k hk
          simp only [List.length_cons] at h1
          simp only [Nat.pred_eq_sub_one]
          omega
        obtain ⟨m,hm,mp,ms⟩ := ih q hq bq
        have recover : q.map Nat.succ = p' := by
          unfold q
          rw [List.map_map]
          have he : List.map (Nat.succ ∘ Nat.pred) p' = List.map id p' := by
            apply List.map_congr_left
            intro k hk
            have := hp k hk
            simp only [Function.comp_apply,id_eq,Nat.pred_eq_sub_one]; omega
          simpa only [List.map_id] using he
        refine ⟨false::m,by simpa using hm,by simp [positions,mp,recover,p'],?_⟩
        change select (a::w) (false::m) = p'.map (fun i => (a::w)[i]?.getD false)
        rw [select_cons_false,ms]
        calc
          _ = (q.map Nat.succ).map (fun i => (a::w)[i]?.getD false) := by
            simp
          _ = _ := by rw [recover]

private theorem jump_span (j s t : Nat) (path : List Nat)
    (h : Hops j (s::(path++[t]))) : t ≤ s+j*(path.length+1) := by
  induction path generalizing s with
  | nil => simpa using h.2.1
  | cons a path ih =>
    have h1 := h.2.1
    have hh := ih a h.2.2
    simp only [List.length_cons,Nat.mul_succ] at hh ⊢
    omega

/-- A fully crossed mask of length L keeps r symbols, so L+1 ≤ j*(r+1). -/
private theorem cross_bound (j : Nat) (u m v : List Bool)
    (h : Hops j (positions (u++m++v))) (hl : 0 < hits u) (hr : 0 < hits v) :
    m.length+1 ≤ j*(hits m+1) := by
  have upl : positions u ≠ [] := List.length_pos_iff.mp (by simpa using hl)
  have vpl : positions v ≠ [] := List.length_pos_iff.mp (by simpa using hr)
  obtain ⟨t,ts,ht⟩ := List.exists_cons_of_ne_nil vpl
  rcases List.eq_nil_or_concat (positions u) with eu | ⟨r,s,hs⟩
  · exact False.elim (upl eu)
  · have hs' : s ∈ positions u := by rw [hs,List.concat_eq_append]; simp
    have hslt := positions_bound hs'
    rw [positions_append,positions_append,ht,hs,List.concat_eq_append,
        List.map_cons,List.append_assoc,List.append_assoc] at h
    have hh := (Hops.split r _ h).2
    have hx : Hops j ((s::((positions m).map (u.length+·)++[(u++m).length+t])) ++
        ts.map ((u++m).length+·)) := by
      simpa only [List.cons_append,List.append_assoc,List.singleton_append,List.nil_append] using hh
    have hhh := (Hops.split _ _ hx).1
    have hspan := jump_span j s ((u++m).length+t) ((positions m).map (u.length+·)) hhh
    simp only [List.length_append,List.length_map,length_positions] at hspan
    omega

/-! ## Alternating pairs of runs -/

/-- A short run has length j. A long run has j+1 groups of length j. -/
def long (j : Nat) : Nat := j*(j+1)

def runLen (j : Nat) (b : Bool) : Nat := if b then long j else j

private theorem runLen_bounds (j : Nat) (b : Bool) : j ≤ runLen j b ∧ runLen j b ≤ long j := by
  have hh : j ≤ long j := by exact Nat.le_mul_of_pos_right j (by omega)
  cases b <;> simp [runLen,hh]

def tokenText (j : Nat) (x : Token) : List Bool :=
  List.replicate (runLen j x.1) false ++ List.replicate (runLen j x.2) true

def encode (j : Nat) (xs : List Token) : List Bool :=
  xs.flatMap (tokenText j)

private theorem encode_long {j : Nat} (hj : 0 < j) (xs : List Token) :
    xs.length ≤ (encode j xs).length := by
  induction xs with
  | nil => simp [encode]
  | cons a t ih =>
    have hp := (runLen_bounds j a.1).1
    simp only [encode,List.flatMap_cons,tokenText,List.length_cons,List.length_append,
        List.length_replicate] at *
    omega

structure Sample where
  token : Token
  onZero : List Bool
  onOne : List Bool

def Sample.valid (j : Nat) (s : Sample) : Prop :=
  s.onZero.length = runLen j s.token.1 ∧ s.onOne.length = runLen j s.token.2

def Sample.marks (s : Sample) : List Bool := s.onZero ++ s.onOne
def Sample.counts (s : Sample) : Nat × Nat := (hits s.onZero,hits s.onOne)
def Sample.active (s : Sample) : Prop := 0 < hits s.marks

def marks (xs : List Sample) : List Bool := xs.flatMap Sample.marks
def counts (xs : List Sample) : List (Nat × Nat) := xs.map Sample.counts

def pairText (q : Nat × Nat) : List Bool :=
  List.replicate q.1 false ++ List.replicate q.2 true

def expandCounts (qs : List (Nat × Nat)) : List Bool := qs.flatMap pairText
def reading (xs : List Sample) : List Bool := expandCounts (counts xs)

@[simp] private theorem marks_nil : marks [] = [] := rfl
@[simp] private theorem marks_cons (x : Sample) (xs : List Sample) :
    marks (x::xs) = x.marks ++ marks xs := rfl
@[simp] private theorem marks_app (u v : List Sample) :
    marks (u++v) = marks u ++ marks v := List.flatMap_append
@[simp] private theorem reading_nil : reading [] = [] := rfl
@[simp] private theorem reading_cons (x : Sample) (xs : List Sample) :
    reading (x::xs) = pairText x.counts ++ reading xs := rfl
@[simp] private theorem reading_app (u v : List Sample) :
    reading (u++v) = reading u ++ reading v := by
  simp [reading,counts,expandCounts,List.flatMap_append]

@[simp] private theorem hits_append (u v : List Bool) :
    hits (u++v) = hits u + hits v := List.countP_append

private theorem hits_le (m : List Bool) : hits m ≤ m.length := by
  simpa [hits,List.countP_eq_length_filter] using List.length_filter_le id m

private theorem select_append {u v m n : List Bool} (h : u.length = m.length) :
    select (u++v) (m++n) = select u m ++ select v n := by
  simp [select,List.zip_append h,List.filterMap_append]

private theorem select_homogeneous (a : Bool) (m : List Bool) :
    select (List.replicate m.length a) m = List.replicate (hits m) a := by
  induction m with
  | nil => rfl
  | cons b t ih =>
    cases b
    · simp [select_cons_false,ih,hits,List.replicate_succ]
    · simp [select_cons_true,ih,hits,List.replicate_succ]

private theorem samples_of_mask (j : Nat) (xs : List Token) (m : List Bool)
    (h : m.length = (encode j xs).length) :
    ∃ tr : List Sample, tr.map Sample.token = xs ∧ marks tr = m ∧
        reading tr = select (encode j xs) m ∧ ∀ s ∈ tr, s.valid j := by
  induction xs generalizing m with
  | nil =>
    have e : m = [] := List.eq_nil_of_length_eq_zero h
    subst m
    exact ⟨[],rfl,rfl,rfl,by simp⟩
  | cons c xs ih =>
    let a := runLen j c.1
    let b := runLen j c.2
    have him : m.length = a + b + (encode j xs).length := by
      simpa [encode,tokenText,List.flatMap_cons,a,b,Nat.add_assoc] using h
    let z := m.take a
    let rem := m.drop a
    let o := rem.take b
    let last := rem.drop b
    have hrem : rem.length = b + (encode j xs).length := by
      simp only [rem,List.length_drop]; omega
    have hz : z.length = a := by simp only [z,List.length_take]; omega
    have ho : o.length = b := by simp only [o,List.length_take]; omega
    have hlast : last.length = (encode j xs).length := by
      simp only [last,List.length_drop]; omega
    have hm : z ++ (o++last) = m := by
      have hh := List.take_append_drop b rem
      change o++last = rem at hh
      rw [hh]; exact List.take_append_drop a m
    obtain ⟨tr,htr,hmt,hrt,hv⟩ := ih last hlast
    let s : Sample := ⟨c,z,o⟩
    refine ⟨s::tr,by simp [s,htr],by simp [Sample.marks,s,hmt,List.append_assoc,hm],?_ ,?_⟩
    · simp only [reading_cons,hrt]
      rw [← hm]
      change _ = select ((List.replicate a false ++ List.replicate b true) ++ encode j xs) _
      rw [List.append_assoc,select_append (by simpa using hz.symm),
          select_append (by simpa using ho.symm)]
      change List.replicate (hits z) false ++ List.replicate (hits o) true ++ _ = _
      rw [← hz,← ho,select_homogeneous,select_homogeneous,List.append_assoc]
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact ⟨hz,ho⟩
      · exact hv t ht

private theorem hits_of_sample_le {j : Nat} (s : Sample) (hv : s.valid j) :
    hits s.onZero ≤ long j ∧ hits s.onOne ≤ long j := by
  exact ⟨Nat.le_trans (hits_le _) (hv.1 ▸ (runLen_bounds j s.token.1).2),
    Nat.le_trans (hits_le _) (hv.2 ▸ (runLen_bounds j s.token.2).2)⟩

private theorem length_reading_bound {j : Nat} (xs : List Sample) (h : ∀ s ∈ xs, s.valid j) :
    (reading xs).length ≤ (2*long j) * xs.length := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    have ⟨h0,h1⟩ := hits_of_sample_le a (h a List.mem_cons_self)
    have ht := ih (fun s hs => h s (List.mem_cons_of_mem _ hs))
    simp only [reading_cons, pairText,Sample.counts,List.length_append,List.length_replicate,
      List.length_cons,Nat.mul_succ]
    omega

private theorem empty_reading (xs : List Sample) (h : ∀ s ∈ xs, ¬s.active) :
    reading xs = [] := by
  induction xs with
  | nil => rfl
  | cons a t ih =>
    have hx := h a List.mem_cons_self
    simp only [Sample.active,Sample.marks,hits_append] at hx
    have h0 : hits a.onZero = 0 := by omega
    have h1 : hits a.onOne = 0 := by omega
    simp [pairText,Sample.counts,h0,h1,ih (fun s hs => h s (List.mem_cons_of_mem _ hs))]

private theorem list_member_split {α : Type} {x : α} {l : List α} (h : x ∈ l) :
    ∃ u v, l = u++x::v := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    rcases List.mem_cons.mp h with rfl | ht
    · exact ⟨[],t,rfl⟩
    · obtain ⟨u,v,rfl⟩ := ih ht
      exact ⟨a::u,v,rfl⟩

private theorem hits_marks {s : Sample} {xs : List Sample} (hs : s ∈ xs) :
    hits s.marks ≤ hits (marks xs) := by
  obtain ⟨u,v,rfl⟩ := list_member_split hs
  simp only [marks_app,marks_cons,hits_append]
  omega

private theorem first_active (xs : List Sample) :
    (∀ s ∈ xs, ¬s.active) ∨ ∃ u a t, xs = u++a::t ∧ a.active ∧ ∀ s ∈ u, ¬s.active := by
  induction xs with
  | nil => exact .inl (by simp)
  | cons a t ih =>
    by_cases h : a.active
    · exact .inr ⟨[],a,t,rfl,h,by simp⟩
    · rcases ih with H | ⟨u,b,v,rfl,ha,hu⟩
      · exact .inl (by simpa using ⟨h,H⟩)
      · exact .inr ⟨a::u,b,v,rfl,ha,by simpa using ⟨h,hu⟩⟩

private theorem last_active (xs : List Sample) :
    (∀ s ∈ xs, ¬s.active) ∨ ∃ u a t, xs = u++[a]++t ∧ a.active ∧ ∀ s ∈ t, ¬s.active := by
  rcases first_active xs.reverse with H | ⟨u,a,t,he,ha,hu⟩
  · exact .inl (by simpa using H)
  · refine .inr ⟨t.reverse,a,u.reverse,?_ ,ha,by simpa using hu⟩
    have he' := congrArg List.reverse he
    simpa [List.reverse_append,List.reverse_cons,List.append_assoc] using he'

private theorem cross_decode (j : Nat) (b : Bool) (Lft m Rgt : List Bool)
    (h : Hops j (positions (Lft++m++Rgt))) (hl : 0 < hits Lft) (hr : 0 < hits Rgt)
    (hs : m.length = runLen j b) :
    0 < hits m ∧ decide (j < hits m) = b := by
  have hb := cross_bound j Lft m Rgt h hl hr
  have h0 : 0 < hits m := by
    have hh := (runLen_bounds j b).1
    cases e : hits m with
    | zero => rw [e,Nat.zero_add,Nat.mul_one] at hb; omega
    | succ k => omega
  refine ⟨h0,?_⟩
  have hu := hits_le m
  cases b with
  | false => simp [runLen] at hs; simp [show ¬j < hits m by omega]
  | true =>
    simp [runLen,long] at hs
    have hl : j < hits m := by
      by_cases e : j < hits m
      · exact e
      · have hh := Nat.mul_le_mul_left j (show hits m+1 ≤ j+1 by omega)
        omega
    simp [hl]

private def grab (c : Bool) : List Bool → Nat × List Bool
  | [] => (0,[])
  | a::w => if a = c then ((grab c w).1+1,(grab c w).2) else (0,a::w)

private theorem grab_prefix (c : Bool) (n : Nat) (w : List Bool) (h : w.head? ≠ some c) :
    grab c (List.replicate n c ++ w) = (n,w) := by
  induction n with
  | zero =>
    cases w with
    | nil => rfl
    | cons a t =>
      have hh : a ≠ c := fun e => h (congrArg some e)
      simp [grab,hh]
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append]
    simp [grab,ih]

private def parsePairs : Nat → List Bool → List (Nat × Nat)
  | 0,_ => []
  | _+1, [] => []
  | n+1, a::w =>
    let x := grab false (a::w)
    let y := grab true x.2
    (x.1,y.1) :: parsePairs n y.2

private theorem parsePairs_step {w : List Bool} (h : w ≠ []) (n : Nat) :
    parsePairs (n+1) w =
      let x := grab false w
      let y := grab true x.2
      (x.1,y.1) :: parsePairs n y.2 := by
  cases w <;> simp_all [parsePairs]

/-- At each token boundary both the preceding one-run and succeeding zero-run exist.
    At the two global endpoints, one run may be absent. -/
private def Separated : List (Nat × Nat) → Prop
  | [] => True
  | [x] => 0 < x.1 + x.2
  | x::y::t => 0 < x.2 ∧ 0 < y.1 ∧ Separated (y::t)

private theorem sep_head {q : Nat × Nat} {xs : List (Nat × Nat)} (h : Separated (q::xs)) :
    0 < q.1 + q.2 := by
  cases xs with
  | nil => exact h
  | cons y ys =>
    have := h.1
    omega

private theorem sep_len {qs : List (Nat × Nat)} (h : Separated qs) :
    qs.length ≤ (expandCounts qs).length := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    have hp := sep_head h
    have hs : Separated qs := by cases qs <;> first | trivial | exact h.2.2
    have hh := ih hs
    simp [expandCounts,pairText,List.flatMap_cons] at hh ⊢
    omega

private theorem head_rep_cons {n : Nat} {c : Bool} (h : 0 < n) (w : List Bool) :
    (List.replicate n c ++ w).head? = some c := by
  cases n with
  | zero => omega
  | succ n => simp [List.replicate_succ]

private theorem parse_correct {qs : List (Nat × Nat)} (sep : Separated qs) (fuel : Nat)
    (hf : qs.length ≤ fuel) : parsePairs fuel (expandCounts qs) = qs := by
  induction qs generalizing fuel with
  | nil => cases fuel <;> rfl
  | cons q qs ih =>
    have hp := sep_head sep
    cases fuel with
    | zero => simp at hf
    | succ fuel =>
      have nh : expandCounts (q::qs) ≠ [] := by
        apply List.length_pos_iff.mp
        simp [expandCounts,pairText]; omega
      rw [parsePairs_step nh]
      simp only [expandCounts,List.flatMap_cons,pairText,List.append_assoc]
      change (let x := grab false (List.replicate q.1 false ++
            (List.replicate q.2 true ++ expandCounts qs))
              let y := grab true x.2
              (x.1,y.1)::parsePairs fuel y.2) = _
      have h1 : (List.replicate q.2 true ++ expandCounts qs).head? ≠ some false := by
        by_cases q2 : 0 < q.2
        · rw [head_rep_cons q2]; decide
        · cases qs with
          | nil => simp [show q.2 = 0 by omega,expandCounts]
          | cons r rs => exact False.elim (q2 sep.1)
      have h2 : (expandCounts qs).head? ≠ some true := by
        cases qs with
        | nil => decide
        | cons r rs =>
          simp only [expandCounts,List.flatMap_cons,pairText,List.append_assoc]
          rw [head_rep_cons sep.2.1]; decide
      have hs : Separated qs := by cases qs <;> first | trivial | exact sep.2.2
      rw [grab_prefix _ _ _ h1]
      dsimp only
      rw [grab_prefix _ _ _ h2]
      simp only [ih hs fuel (by simpa using hf)]

/-- Read the run lengths, discard the two touched endpoint tokens, decode the rest. -/
def decodeRead (j : Nat) (w : List Bool) : List Token :=
  (parsePairs w.length w).tail.dropLast |>.map (fun q => (decide (j < q.1),decide (j < q.2)))

private theorem separated_ends (a b : Nat × Nat) (qs : List (Nat × Nat))
    (ha : 0 < a.2) (hb : 0 < b.1)
    (h : ∀ q ∈ qs, 0 < q.1 ∧ 0 < q.2) :
    Separated (a::(qs++[b])) := by
  induction qs generalizing a with
  | nil => exact ⟨ha,hb,by simp [Separated]; omega⟩
  | cons q qs ih =>
    have hq := h q List.mem_cons_self
    exact ⟨ha,hq.1,ih q hq.2 (fun r hr => h r (List.mem_cons_of_mem _ hr))⟩

private theorem decodeRead_eq {j : Nat} {a b : Sample} {xs : List Sample}
    (ha : 0 < hits a.onOne) (hb : 0 < hits b.onZero)
    (hp : ∀ s ∈ xs, 0 < hits s.onZero ∧ 0 < hits s.onOne)
    (ht : ∀ s ∈ xs, (decide (j < hits s.onZero),decide (j < hits s.onOne)) = s.token) :
    decodeRead j (reading (a::(xs++[b]))) = xs.map Sample.token := by
  have hsep : Separated (counts (a::(xs++[b]))) := by
    simp only [counts,List.map_cons,List.map_append,List.map_nil]
    apply separated_ends _ _ _ ha hb
    intro q hq
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hq
    exact hp s hs
  unfold decodeRead
  change (parsePairs _ (expandCounts _)).tail.dropLast.map _ = _
  rw [parse_correct hsep _ (show (counts (a::(xs++[b]))).length ≤ (reading (a::(xs++[b]))).length from sep_len hsep)]
  simp only [counts,List.map_cons,List.map_append,List.map_nil,List.tail_cons,List.dropLast_concat,List.map_map]
  apply List.map_congr_left
  intro s hs
  exact ht s hs

/-- The original model: the index list chooses a reading of a finite word. -/
def Read (j : Nat) (text out : List Bool) : Prop :=
  ∃ path : List Nat, Hops j path ∧ (∀ i ∈ path, i < text.length) ∧
    path.map (fun i => text[i]?.getD false) = out

private theorem Read.split {j : Nat} {t u v : List Bool} (hr : Read j t (u++v)) :
    Read j t u ∧ Read j t v := by
  obtain ⟨p,hp,hb,he⟩ := hr
  obtain ⟨l,r,rfl,hl,hr⟩ := List.map_eq_append_iff.mp he
  have hh := Hops.split l r hp
  exact ⟨⟨l,hh.1,fun i hi => hb i (List.mem_append_left _ hi),hl⟩,
         ⟨r,hh.2,fun i hi => hb i (List.mem_append_right _ hi),hr⟩⟩

private theorem Read.extend {j : Nat} {w text : List Bool} {n : Nat}
    (h : Read j (text.take n) w) : Read j text w := by
  obtain ⟨path,hp,hh,hm⟩ := h
  refine ⟨path,hp,?_ ,?_⟩
  · intro i hi
    have := hh i hi
    simp only [List.length_take] at this
    omega
  · rw [←hm]
    apply List.map_congr_left
    intro i hi
    have hlt : i < n := by
      have := hh i hi
      simp only [List.length_take] at this
      omega
    rw [List.getElem?_take,ite_eq_left hlt]

private theorem sample_inside {j : Nat} {l r : List Sample} {s : Sample}
    (h : Hops j (positions (marks (l++s::r)))) (hl : 0 < hits (marks l))
    (hr : 0 < hits (marks r)) (hs : s.valid j) :
    (0 < hits s.onZero ∧ 0 < hits s.onOne) ∧
       (decide (j < hits s.onZero),decide (j < hits s.onOne)) = s.token := by
  have h0 := cross_decode j s.token.1 (marks l) s.onZero (s.onOne++marks r)
    (by simpa [Sample.marks,List.append_assoc] using h) hl (by simp; omega) hs.1
  have h1 := cross_decode j s.token.2 (marks l++s.onZero) s.onOne (marks r)
    (by simpa [Sample.marks,List.append_assoc] using h) (by simp; omega) hr hs.2
  exact ⟨⟨h0.1,h1.1⟩,Prod.ext h0.2 h1.2⟩

private theorem first_one {j : Nat} {pre r : List Sample} {a : Sample}
    (h : Hops j (positions (marks (pre++a::r)))) (hr : 0 < hits (marks r))
    (ha : a.active) (hv : a.valid j) : 0 < hits a.onOne := by
  by_cases hz : 0 < hits a.onZero
  · exact (cross_decode j a.token.2 (marks pre++a.onZero) a.onOne (marks r)
        (by simpa [Sample.marks,List.append_assoc] using h) (by simp; omega) hr hv.2).1
  · simp only [Sample.active,Sample.marks,hits_append] at ha
    omega

private theorem last_zero {j : Nat} {l post : List Sample} {b : Sample}
    (h : Hops j (positions (marks (l++b::post)))) (hl : 0 < hits (marks l))
    (hb : b.active) (hv : b.valid j) : 0 < hits b.onZero := by
  by_cases ho : 0 < hits b.onOne
  · exact (cross_decode j b.token.1 (marks l) b.onZero (b.onOne++marks post)
        (by simpa [Sample.marks,List.append_assoc] using h) hl (by simp; omega) hv.1).1
  · simp only [Sample.active,Sample.marks,hits_append] at hb
    omega

private theorem decodeSamples {j : Nat} (xs : List Sample)
    (h : Hops j (positions (marks xs))) (hv : ∀ s ∈ xs, s.valid j)
    (hbig : 2*long j < (reading xs).length) :
    ∃ a b m u v,
      xs = u++a::(m++[b]++v) ∧ decodeRead j (reading xs) = m.map Sample.token ∧
      (reading xs).length ≤ (2*long j)*(m.length+2) := by
  rcases first_active xs with hz | ⟨u,a,r,he,ha,hu⟩
  · rw [empty_reading xs hz] at hbig
    simp at hbig
  · subst xs
    rcases last_active r with hr | ⟨m,b,v,he,hb,hv'⟩
    · have he : reading (u++a::r) = reading [a] := by
        simp [empty_reading u hu,empty_reading r hr]
      rw [he] at hbig
      have hh := length_reading_bound [a] (fun s hs => hv s (by simp_all))
      simp at hh hbig
      omega
    · subst r
      have hp (s : Sample) (hs : s ∈ m) :
          (0 < hits s.onZero ∧ 0 < hits s.onOne) ∧
            (decide (j < hits s.onZero),decide (j < hits s.onOne)) = s.token := by
        obtain ⟨l,r,he⟩ := list_member_split hs
        have hpath : Hops j (positions (marks ((u++a::l)++s::(r++[b]++v)))) := by
          simpa [he,List.append_assoc,Sample.marks] using h
        have hla := hits_marks (show a ∈ u++a::l by simp)
        have hrb := hits_marks (show b ∈ r++[b]++v by simp)
        refine sample_inside hpath (Nat.lt_of_lt_of_le ha hla) (Nat.lt_of_lt_of_le hb hrb) ?_
        apply hv
        simp [hs]
      have hlast : Hops j (positions (marks ((u++a::m)++b::v))) := by simpa [List.append_assoc] using h
      have hla := hits_marks (show a ∈ u++a::m by simp)
      have hrb := hits_marks (show b ∈ m++[b]++v by simp)
      have oneA := first_one h (Nat.lt_of_lt_of_le hb hrb) ha (hv _ (by simp))
      have zeroB := last_zero hlast (Nat.lt_of_lt_of_le ha hla) hb (hv _ (by simp))
      have hread : reading (u++a::(m++[b]++v)) = reading (a::(m++[b])) := by
        simp [empty_reading u hu,empty_reading v hv',List.append_assoc]
      refine ⟨a,b,m,u,v,rfl,?_ ,?_⟩
      · rw [hread]
        exact decodeRead_eq oneA zeroB (fun s hs => (hp s hs).1) (fun s hs => (hp s hs).2)
      · rw [hread]
        have hl := length_reading_bound (a::(m++[b])) (fun s hs => hv s (by
          simp only [List.mem_append,List.mem_cons] at hs ⊢
          rcases hs with e | e | e
          · exact .inr (.inl e)
          · exact .inr (.inr (.inl (.inl e)))
          · exact .inr (.inr (.inl (.inr e)))))
        simpa [show m.length+1+1 = m.length+2 by omega] using hl

/-- A reading longer than an endpoint token identifies a contiguous token factor. -/
theorem decode_factor {j : Nat} {xs : List Token} {w : List Bool} (h : Read j (encode j xs) w)
    (hbig : 2*long j < w.length) :
    ∃ l r, xs = l ++ decodeRead j w ++ r ∧
      w.length ≤ (2*long j)*((decodeRead j w).length+2) := by
  obtain ⟨p,hp,hb,rfl⟩ := h
  obtain ⟨mask,hm,he,hs⟩ := mask_of_path j (encode j xs) p hp hb
  obtain ⟨tr,htr,hmt,hrt,hv⟩ := samples_of_mask j xs mask hm
  rw [←hs,←hrt] at hbig ⊢
  obtain ⟨a,b,m,u,v,hp,hd,hl⟩ := decodeSamples tr (by rw [hmt,he]; exact hp) hv hbig
  rw [hd]
  apply Exists.intro (u.map Sample.token ++ [a.token])
  apply Exists.intro (b.token :: v.map Sample.token)
  refine ⟨?_,by simpa using hl⟩
  rw [hp,List.map_append,List.map_cons,List.map_append,List.map_append,List.map_singleton] at htr
  simpa [List.append_assoc] using htr.symm

/-! ## Compressing the description of a forbidden factor -/

variable {α : Type}

def Nonerasing (p : List α) (f : α → List Bool) : Prop :=
  ∀ a ∈ p, f a ≠ []

/-- A pattern occurs exactly when a substitution image can be read with the given jumps. -/
def Occurs (j : Nat) (p : List α) (w : List Bool) : Prop :=
  ∃ f : α → List Bool, Nonerasing p f ∧ Read j w (p.flatMap f)

private theorem Occurs.extend {j : Nat} {p : List α} {w : List Bool} {n : Nat}
    (h : Occurs j p (w.take n)) : Occurs j p w := by
  obtain ⟨f,hf,hr⟩ := h
  exact ⟨f,hf,hr.extend⟩

private theorem Occurs.factor {j : Nat} {l q r : List α} {w : List Bool}
    (h : Occurs j (l++q++r) w) : Occurs j q w := by
  obtain ⟨f,hf,hr⟩ := h
  rw [List.flatMap_append,List.flatMap_append] at hr
  exact ⟨f,fun a ha => hf a (by simp [ha]),hr.split.1.split.2⟩

private theorem flatMap_congr_left {β : Type} {l : List α} {f g : α → List β}
    (h : ∀ a ∈ l, f a = g a) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a t ih => rw [List.flatMap_cons,List.flatMap_cons,h _ List.mem_cons_self,
      ih (fun x hx => h _ (List.mem_cons_of_mem _ hx))]

variable [DecidableEq α]

private def wordCode : List Bool → List Token
  | [] => []
  | [b] => [(b,true)]
  | b::d::t => (b,false)::wordCode (d::t)

private def uncode (acc : List Bool) : List Token → List (List Bool)
  | [] => []
  | (b,stop)::t =>
      if stop then (acc++[b])::uncode [] t else uncode (acc++[b]) t

private theorem wordCode_length (w : List Bool) : (wordCode w).length = w.length := by
  induction w with
  | nil => rfl
  | cons a t ih => cases t <;> simp [wordCode,ih]

private theorem uncode_word (w : List Bool) (hw : w ≠ []) (r : List Token) (acc : List Bool) :
    uncode acc (wordCode w++r) = (acc++w)::uncode [] r := by
  induction w generalizing acc with
  | nil => simp at hw
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t =>
      simp only [wordCode,List.cons_append, uncode, Bool.false_eq_true,ite_false]
      rw [ih (by simp)]
      simp [List.append_assoc]

private theorem uncode_all (imgs : List (List Bool)) (h : ∀ w ∈ imgs, w ≠ []) :
    uncode [] (imgs.flatMap wordCode) = imgs := by
  induction imgs with
  | nil => rfl
  | cons w t ih =>
    rw [List.flatMap_cons,uncode_word w (h w List.mem_cons_self),List.nil_append]
    rw [ih (fun u hu => h u (List.mem_cons_of_mem _ hu))]

private def lookup (vars : List α) (imgs : List (List Bool)) (a : α) : List Bool :=
  match vars, imgs with
  | b::vars,w::imgs => if a=b then w else lookup vars imgs a
  | _,_ => []

private theorem lookup_imgs (vars : List α) (f : α → List Bool) (a : α) (h : a ∈ vars) :
    lookup vars (vars.map f) a = f a := by
  induction vars with
  | nil => simp at h
  | cons b t ih =>
    by_cases e : a = b
    · simp [lookup,e]
    · simp [lookup,e,ih (by simpa [e] using h)]

private def budget (vars : List α) (f : α → List Bool) : Nat :=
  (vars.flatMap (fun x => wordCode (f x))).length

private def weight (vars p : List α) (f : α → List Bool) : Nat :=
  (vars.map (fun x => p.count x * (f x).length)).sum

private theorem weight_cons (vars p : List α) (f : α → List Bool) (a : α) (hd : vars.Nodup) :
    weight vars (a::p) f = weight vars p f + if a ∈ vars then (f a).length else 0 := by
  induction vars with
  | nil => simp [weight]
  | cons b t ih =>
    rw [List.nodup_cons] at hd
    by_cases e : a = b
    · subst b
      have hh := ih hd.2
      simp only [hd.1,ite_false,Nat.add_zero] at hh
      change (a::p).count a * (f a).length + weight t (a::p) f =
        (p.count a * (f a).length + weight t p f) + (if a ∈ a::t then (f a).length else 0)
      rw [hh]
      simp only [List.count_cons,beq_self_eq_true,ite_true,List.mem_cons_self,
        Nat.add_mul,Nat.one_mul]
      omega
    · have hh := ih hd.2
      simp only [weight,List.map_cons,List.sum_cons,List.count_cons,beq_iff_eq,
        ite_eq_right e,Nat.add_zero,List.mem_cons] at hh ⊢
      rw [hh]
      by_cases h : a ∈ t <;> simp [e,h,Nat.add_assoc]

private theorem weight_le_image (vars p : List α) (f : α → List Bool) (hd : vars.Nodup) :
    weight vars p f ≤ (p.flatMap f).length := by
  induction p with
  | nil =>
    induction vars with
    | nil => exact Nat.le_refl _
    | cons a t ih =>
      have hh := ih ((List.nodup_cons.mp hd).2)
      simpa only [weight,List.map_cons,List.sum_cons,List.count_nil,Nat.zero_mul,Nat.zero_add] using hh
  | cons a r ih =>
    rw [weight_cons vars r f a hd,List.flatMap_cons,List.length_append]
    by_cases he : a ∈ vars
    · simp only [ite_eq_left he]; omega
    · simp only [ite_eq_right he]; omega

private theorem budget_le_weight (M : Nat) (vars p : List α) (f : α → List Bool)
    (h : ∀ a ∈ vars, M ≤ p.count a) : M * budget vars f ≤ weight vars p f := by
  induction vars with
  | nil => simp [weight,budget]
  | cons a vars ih =>
    have hh := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    have ha := Nat.mul_le_mul_right (f a).length (h a List.mem_cons_self)
    simp only [budget,weight,List.flatMap_cons,List.length_append,wordCode_length,
      Nat.mul_add,List.map_cons,List.sum_cons]
    exact Nat.add_le_add ha hh

def multiplicity (j : Nat) : Nat := 12 * long j

private def decodeCode (j : Nat) (vars p : List α) (code : List Token) : List Token :=
  decodeRead j (p.flatMap (lookup vars (uncode [] code)))

private theorem many_copies_avoid {j : Nat} (hj : 0 < j) (vars p : List α)
    (hd : vars.Nodup) (hv : vars ≠ []) (hp : ∀ a ∈ p, a ∈ vars)
    (hm : ∀ a ∈ vars, multiplicity j ≤ p.count a) (n : Nat) :
    ∃ w : List Bool, w.length = n ∧ ¬Occurs j p w := by
  obtain ⟨xs,hxs,hgood⟩ := exists_good (decodeCode j vars p) n
  let text := encode j xs
  have hn := encode_long hj xs
  have hL : 0 < long j := Nat.mul_pos hj (by omega)
  have hM : 0 < multiplicity j := by simp [multiplicity]; exact hL
  refine ⟨text.take n,by simp [text,hxs] at hn ⊢; omega,?_⟩
  intro ho
  obtain ⟨f,hf,hr⟩ := ho.extend
  have hfa : ∀ a ∈ vars, f a ≠ [] := by
    intro a ha
    apply hf a
    exact List.count_pos_iff.mp (Nat.lt_of_lt_of_le hM (hm a ha))
  let code := (vars.flatMap (fun x => wordCode (f x)))
  have hec : uncode [] code = vars.map f := by
    unfold code
    rw [← List.flatMap_map]
    exact uncode_all _ (by
      intro w hw
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hw
      exact hfa a ha)
  have hS : 0 < code.length := by
    obtain ⟨a,t,e⟩ := List.exists_cons_of_ne_nil hv
    have ha : a ∈ vars := e ▸ List.mem_cons_self
    have hpos := List.length_pos_iff.mpr (hfa a ha)
    simp [code,e,List.flatMap_cons,wordCode_length]
    omega
  have hbound : (12*long j)*code.length ≤ (p.flatMap f).length :=
    Nat.le_trans (budget_le_weight _ vars p f hm) (weight_le_image vars p f hd)
  have hb' : (12*long j) ≤ (p.flatMap f).length :=
    Nat.le_trans (Nat.le_mul_of_pos_right _ hS) hbound
  have hbig : 2*long j < (p.flatMap f).length := by omega
  obtain ⟨l,r,he,hu⟩ := decode_factor hr hbig
  let out := decodeRead j (p.flatMap f)
  have hdOut : out = decodeCode j vars p code := by
    unfold decodeCode
    rw [hec]
    change decodeRead j (p.flatMap f) = decodeRead j (p.flatMap (lookup vars (vars.map f)))
    congr 1
    apply flatMap_congr_left
    intro a ha
    exact (lookup_imgs vars f a (hp a ha)).symm
  have hs : (2*long j)*(6*code.length) ≤ (2*long j)*(out.length+2) := by
    have e : (2*long j)*(6*code.length) = (12*long j)*code.length := by
      calc
        _ = (2*6)*long j*code.length := by ac_rfl
        _ = _ := rfl
    rw [e]
    exact Nat.le_trans hbound hu
  have hh := Nat.le_of_mul_le_mul_left hs (by omega)
  exact hgood code out l r ⟨List.length_pos_iff.mp hS,hdOut,by omega⟩ (by simpa [List.append_assoc,out] using he)

/-! ## A possibly rare variable and the original question -/

private theorem peel (a : α) (p : List α) :
    ∃ l r, p = l++r ∧ a ∉ l ∧ (r = [] ∨ ∃ t, r = a::t) := by
  induction p with
  | nil => exact ⟨[],[],rfl,by simp,.inl rfl⟩
  | cons b t ih =>
    by_cases h : a = b
    · subst b
      exact ⟨[],a::t,rfl,by simp,.inr ⟨t,rfl⟩⟩
    · obtain ⟨l,r,rfl,ha,hr⟩ := ih
      exact ⟨b::l,r,rfl,by simp [h,ha],hr⟩

private theorem factor_without (a : α) (p : List α) (c : Nat)
    (h : (p.count a + 1)*c ≤ p.length) :
    ∃ l q r, p=l++q++r ∧ a ∉ q ∧ c ≤ q.length := by
  generalize he : p.length = n
  induction n using Nat.strongRecOn generalizing p with
  | ind n ih =>
    obtain ⟨l,r,hp,ha,hv⟩ := peel a p
    have hc : p.count a = r.count a := by
      rw [hp,List.count_append,List.count_eq_zero.mpr ha,Nat.zero_add]
    by_cases hl : c ≤ l.length
    · exact ⟨[],l,r,hp,ha,hl⟩
    · rcases hv with e | ⟨t,e⟩
      · subst r
        rw [hc,List.count_nil,Nat.zero_add,Nat.one_mul] at h
        simpa [hp] using (False.elim (hl (by simpa [hp] using h)) : False)
      · subst r
        have hn : n = l.length+(t.length+1) := by simp [←he,hp]
        have hh : (t.count a+1)*c ≤ t.length := by
          rw [hc,List.count_cons] at h
          simp only [beq_self_eq_true,ite_true,Nat.add_mul,Nat.one_mul] at h
          rw [Nat.add_mul,Nat.one_mul]
          omega
        obtain ⟨u,v,w,he',hv,hw⟩ := ih t.length (by omega) t hh rfl
        exact ⟨l++a::u,v,w,by simp [hp,he',List.append_assoc],hv,hw⟩

/-- An explicit bound for every positive jump limit and every finite variable alphabet. -/
theorem general_avoidance (j : Nat) (hj : 0 < j) (vars p : List α) (hd : vars.Nodup)
    (hp : ∀ a ∈ p, a ∈ vars) (h : (multiplicity j)^vars.length ≤ p.length)
    (n : Nat) : ∃ w : List Bool, w.length = n ∧ ¬ Occurs j p w := by
  generalize he : vars.length = k
  induction k generalizing vars p with
  | zero =>
    have hv := List.eq_nil_of_length_eq_zero he
    subst vars
    have h0 : p = [] := by
      cases p with
      | nil => rfl
      | cons a t => exact False.elim (List.not_mem_nil (hp a List.mem_cons_self))
    simp [h0] at h
  | succ k ih =>
    by_cases hc : ∀ a ∈ vars, multiplicity j ≤ p.count a
    · exact many_copies_avoid hj vars p hd (List.length_pos_iff.mp (by omega)) hp hc n
    · have hrare : ∃ a ∈ vars, p.count a < multiplicity j := by
        classical
        apply Classical.byContradiction
        intro he
        apply hc
        intro a ha
        by_cases hle : multiplicity j ≤ p.count a
        · exact hle
        · exact False.elim (he ⟨a,ha,by omega⟩)
      obtain ⟨a,ha,hr⟩ := hrare
      have hh := Nat.mul_le_mul_right ((multiplicity j)^k) (show p.count a+1 ≤ multiplicity j by omega)
      rw [he,Nat.pow_succ,Nat.mul_comm] at h
      obtain ⟨l,q,r,hfac,haq,hq⟩ := factor_without a p ((multiplicity j)^k) (Nat.le_trans hh h)
      have hd' := List.Nodup.sublist (List.erase_sublist (a := a)) hd
      have hl' : (vars.erase a).length = k := by rw [List.length_erase_of_mem ha,he]; omega
      have hp' : ∀ b ∈ q, b ∈ vars.erase a := by
        intro b hb
        have hne : b ≠ a := fun e => haq (e ▸ hb)
        apply (List.mem_erase_of_ne hne).mpr
        apply hp
        rw [hfac]
        simp [hb]
      obtain ⟨w,hw,havoid⟩ := ih (vars.erase a) q hd' hp' (by rw [hl']; exact hq) hl'
      refine ⟨w,hw,?_⟩
      rw [hfac]
      exact fun ho => havoid ho.factor

/-- The result with q labelled variables, rather than a list carrying the alphabet. -/
theorem labelled_avoidance (j k : Nat) (hj : 0 < j) (p : List Nat)
    (hp : ∀ a ∈ p, a < k) (h : (multiplicity j)^k ≤ p.length)
    (n : Nat) : ∃ w : List Bool, w.length = n ∧ ¬ Occurs j p w := by
  apply general_avoidance j hj (List.range k) p List.nodup_range (fun a ha => List.mem_range.mpr (hp a ha)) _ n
  simpa using h

/-- Dębski, Pastwa & Węsek (2016), Problem 23.
    Output symbols and pattern variables are independently encoded as Bool. -/
theorem problem23 :
    ∃ threshold : Nat, ∀ p : List Bool, threshold ≤ p.length →
      ∀ n : Nat, ∃ w : List Bool, w.length = n ∧ ¬Occurs 2 p w := by
  refine ⟨5184,?_⟩
  intro p hp n
  have hm : multiplicity 2 ^ ([false,true] : List Bool).length = 5184 := by decide
  apply general_avoidance 2 (by decide) [false,true] p (by decide) _ (by rwa [hm]) n
  intro a _
  cases a <;> decide

-- The readout from Figure 1 (jump limit 2) decodes to one middle token.
example :
    decodeRead 2 [true,true,true,false,false,false,true,false,true] =
      [(true,false)] := by decide

#print axioms goodWords_growth
#print axioms decode_factor
#print axioms general_avoidance
#print axioms labelled_avoidance
#print axioms problem23

end BinaryGrasshopper
