; C01_shortening   expected unsat
(reset)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun h () Int)
(declare-fun l () Int)
(declare-fun u () Int)
(declare-fun x () Int)
(declare-fun v () Int)
(assert
 (<= l h))
(assert
 (or (and (<= u x) (<= x v)) (and (<= v x) (<= x u))))
(assert
 (and (distinct x v) true))
(assert
 (let (($x33 (and (<= l v) (<= v h))))
 (let (($x30 (not (and (<= l x) (<= x h)))))
 (and $x30 $x33))))
(assert
 (let (($x33 (and (<= l v) (<= v h))))
(let (($x39 (and (not (and (<= l u) (<= u h))) $x33)))
(not $x39))))
(check-sat)

; C02_splice   expected unsat
(reset)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun h () Int)
(declare-fun l () Int)
(declare-fun v () Int)
(declare-fun u () Int)
(declare-fun x () Int)
(assert
 (<= l h))
(assert
 (let (($x33 (and (<= l v) (<= v h))))
 (let (($x38 (not (and (<= l u) (<= u h)))))
 (and $x38 $x33))))
(assert
 (let (($x33 (and (<= l v) (<= v h))))
(let (($x29 (and (<= l x) (<= x h))))
(let (($x38 (not (and (<= l u) (<= u h)))))
(let (($x68 (or (and $x38 $x29) (and (not $x29) $x33))))
(not $x68))))))
(check-sat)

; C03_entered_walk_induction   expected unsat
(reset)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun h () Int)
(declare-fun v () Int)
(declare-fun l () Int)
(declare-fun u () Int)
(declare-fun seenPrefix () Bool)
(declare-fun x () Int)
(declare-fun seenEdge () Bool)
(declare-fun certPrefix () Bool)
(declare-fun certEdge () Bool)
(declare-fun hit () Bool)
(assert
 (let (($x33 (and (<= l v) (<= v h))))
 (let (($x38 (not (and (<= l u) (<= u h)))))
 (and $x38 $x33))))
(assert
 (let (($x29 (and (<= l x) (<= x h))))
 (let (($x38 (not (and (<= l u) (<= u h)))))
 (let (($x59 (and $x38 $x29)))
 (=> $x59 seenPrefix)))))
(assert
 (let (($x33 (and (<= l v) (<= v h))))
 (let (($x29 (and (<= l x) (<= x h))))
 (let (($x30 (not $x29)))
 (let (($x34 (and $x30 $x33)))
 (=> $x34 seenEdge))))))
(assert
 (=> seenPrefix certPrefix))
(assert
 (=> seenEdge certEdge))
(assert
 (let (($x105 (or certPrefix certEdge)))
 (=> $x105 hit)))
(assert
 (not hit))
(check-sat)

; C04_unbounded_certificate_transfer   expected unsat
(reset)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun oldEnter (Int Int) Bool)
(declare-fun parent (Int Int) Bool)
(declare-fun newEnter (Int Int) Bool)
(declare-fun cross (Int Int) Bool)
(declare-fun preSupport (Int Int) Bool)
(declare-fun postSupport (Int Int) Bool)
(declare-fun cut () Int)
(declare-fun arc () Int)
(assert
 (forall ((x1 Int) (x2 Int) )(let (($x209 (exists ((x3 Int) )(and (parent x1 x3) (oldEnter x3 x2)))
 ))
 (let (($x180 (newEnter x1 x2)))
 (=> $x180 $x209))))
 )
(assert
 (forall ((x1 Int) (x2 Int) )(let (($x161 (exists ((x3 Int) )(and (preSupport x1 x3) (cross x3 x2)))
 ))
 (let (($x249 (oldEnter x1 x2)))
 (=> $x249 $x161))))
 )
(assert
 (forall ((x1 Int) (x2 Int) (x3 Int) )(let (($x142 (postSupport x1 x3)))
 (let (($x307 (preSupport x2 x3)))
 (let (($x376 (parent x1 x2)))
 (let (($x300 (and $x376 $x307)))
 (=> $x300 $x142))))))
 )
(assert
 (newEnter arc cut))
(assert
 (let (($x299 (exists ((copy Int) )(let (($x251 (cross copy cut)))
(let (($x297 (postSupport arc copy)))
(and $x297 $x251))))
))
(not $x299)))
(check-sat)

; C05_reverse_feasibility   expected unsat
(reset)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun oldEnter (Int Int) Bool)
(declare-fun cut () Int)
(declare-fun parent (Int Int) Bool)
(declare-fun newEnter (Int Int) Bool)
(assert
 (forall ((x1 Int) )(let (($x482 (exists ((x2 Int) )(let (($x370 (oldEnter x2 cut)))
 (and (parent x1 x2) $x370)))
 ))
 (let (($x488 (newEnter x1 cut)))
 (=> $x488 $x482))))
 )
(assert
 (exists ((arc Int) )(newEnter arc cut))
 )
(assert
 (let (($x426 (exists ((pred Int) )(oldEnter pred cut))
))
(not $x426)))
(check-sat)

; C06_one_predecessor   expected unsat
(reset)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun x () Int)
(declare-fun p1 () Int)
(declare-fun p2 () Int)
(declare-fun y2 () Int)
(declare-fun y1 () Int)
(assert
 (= p1 x))
(assert
 (= p2 x))
(assert
 (let (($x516 (= y1 y2)))
 (let (($x352 (= p1 p2)))
 (=> $x352 $x516))))
(assert
 (let (($x516 (= y1 y2)))
(not $x516)))
(check-sat)

; C07_two_predecessors   expected unsat
(reset)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun y2 () Int)
(declare-fun y1 () Int)
(declare-fun p2 () Int)
(declare-fun p1 () Int)
(declare-fun y3 () Int)
(declare-fun p3 () Int)
(declare-fun v () Int)
(declare-fun u () Int)
(assert
 (let (($x516 (= y1 y2)))
 (let (($x352 (= p1 p2)))
 (=> $x352 $x516))))
(assert
 (let (($x354 (= y1 y3)))
 (let (($x353 (= p1 p3)))
 (=> $x353 $x354))))
(assert
 (let (($x414 (= y2 y3)))
 (let (($x204 (= p2 p3)))
 (=> $x204 $x414))))
(assert
 (let (($x19 (= p1 v)))
 (let (($x56 (= p1 u)))
 (or $x56 $x19))))
(assert
 (let (($x502 (= p2 v)))
 (let (($x109 (= p2 u)))
 (or $x109 $x502))))
(assert
 (let (($x364 (= p3 v)))
 (let (($x291 (= p3 u)))
 (or $x291 $x364))))
(assert
 (let (($x258 (and (distinct y1 y2 y3) true)))
(let (($x20 (not $x258)))
(not $x20))))
(check-sat)

; C08_zero_predecessors   expected unsat
(reset)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun preSupport (Int Int) Bool)
(declare-fun copy () Int)
(declare-fun pred () Int)
(declare-fun postSupport (Int Int) Bool)
(declare-fun arc () Int)
(assert
 (let (($x70 (preSupport pred copy)))
 (let (($x243 (postSupport arc copy)))
 (=> $x243 $x70))))
(assert
 (let (($x70 (preSupport pred copy)))
 (not $x70)))
(assert
 (let (($x243 (postSupport arc copy)))
(let (($x720 (not $x243)))
(not $x720))))
(check-sat)

; C09_physical_deduplication   expected unsat
(reset)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun live (Int) Bool)
(declare-fun copy () Int)
(declare-fun actual_cross (Int) Bool)
(declare-fun physical_id (Int) Int)
(assert
 (live copy))
(assert
 (let ((?x508 (physical_id copy)))
 (actual_cross ?x508)))
(assert
 (let (($x180 (exists ((x1 Int) )(let (($x150 (exists ((x2 Int) )(let ((?x117 (physical_id x2)))
(let (($x598 (= ?x117 x1)))
(let (($x258 (live x2)))
(and $x258 $x598)))))
))
(let (($x611 (actual_cross x1)))
(and $x611 $x150))))
))
(not $x180)))
(check-sat)

; C10_three_cut   expected unsat
(reset)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun m () Int)
(declare-fun d () Int)
(assert
 (>= m 1))
(assert
 (>= d 0))
(assert
 (let (($x182 (>= d 1)))
 (let ((?x64 (* 2 m)))
 (let (($x219 (= ?x64 2)))
 (=> $x219 $x182)))))
(assert
 (let ((?x64 (* 2 m)))
(let ((?x527 (+ ?x64 d)))
(let (($x535 (>= ?x527 3)))
(not $x535)))))
(check-sat)

; C11_euler_two_occurrences   expected unsat
(reset)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun p1 () Int)
(declare-fun p2 () Int)
(declare-fun p3 () Int)
(declare-fun y2 () Int)
(declare-fun y1 () Int)
(declare-fun y3 () Int)
(assert
 (let (($x119 (= p1 2)))
 (let (($x510 (= p1 1)))
 (or $x510 $x119))))
(assert
 (let (($x304 (= p2 2)))
 (let (($x110 (= p2 1)))
 (or $x110 $x304))))
(assert
 (let (($x671 (= p3 2)))
 (let (($x512 (= p3 1)))
 (or $x512 $x671))))
(assert
 (let (($x516 (= y1 y2)))
 (let (($x352 (= p1 p2)))
 (=> $x352 $x516))))
(assert
 (let (($x354 (= y1 y3)))
 (let (($x353 (= p1 p3)))
 (=> $x353 $x354))))
(assert
 (let (($x414 (= y2 y3)))
 (let (($x204 (= p2 p3)))
 (=> $x204 $x414))))
(assert
 (let (($x602 (and (distinct y1 y2 y3) true)))
(let (($x479 (not $x602)))
(not $x479))))
(check-sat)

; C12_without_between_fails   expected sat
(reset)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun h () Int)
(declare-fun l () Int)
(declare-fun v () Int)
(declare-fun u () Int)
(declare-fun x () Int)
(assert
 (<= l h))
(assert
 (and (distinct u v) true))
(assert
 (and (distinct x v) true))
(assert
 (let (($x616 (and (<= l v) (<= v h))))
 (let (($x22 (not (and (<= l x) (<= x h)))))
 (and $x22 $x616))))
(assert
 (let (($x616 (and (<= l v) (<= v h))))
(let (($x107 (and (not (and (<= l u) (<= u h))) $x616)))
(not $x107))))
(check-sat)

; C13_copying_fails   expected sat
(reset)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun x () Int)
(declare-fun p1 () Int)
(declare-fun p2 () Int)
(declare-fun y2 () Int)
(declare-fun y1 () Int)
(assert
 (= p1 x))
(assert
 (= p2 x))
(assert
 (let (($x516 (= y1 y2)))
(not $x516)))
(check-sat)

; G01_exit_has_second_exit   expected unsat
(reset)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun u () Int)
(declare-fun l () Int)
(declare-fun h () Int)
(declare-fun v () Int)
(assert
 (< l u))
(assert
 (< u h))
(assert
 (or (< v l) (> v h)))
(assert
 (let (($x12 (or (and (<= u h) (<= h v)) (and (<= v h) (<= h u)))))
(let (($x87 (or (and (<= u l) (<= l v)) (and (<= v l) (<= l u)))))
(let (($x175 (and (or $x87 $x12) (or (not $x87) (not $x12)))))
(not $x175)))))
(check-sat)

; G02_double_shortening   expected unsat
(reset)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun u () Int)
(declare-fun l () Int)
(declare-fun h () Int)
(declare-fun v () Int)
(declare-fun a () Int)
(declare-fun b () Int)
(assert
 (< l u))
(assert
 (< u h))
(assert
 (or (< v l) (> v h)))
(assert
 (and (<= l a) (<= a h)))
(assert
 (and (<= l b) (<= b h)))
(assert
 (and (distinct a u) true))
(assert
 (and (distinct b u) true))
(assert
 (or (and (<= u a) (<= a v)) (and (<= v a) (<= a u))))
(assert
 (let (($x347 (or (and (<= u b) (<= b v)) (and (<= v b) (<= b u)))))
 (not $x347)))
(assert
 (let (($x64 (or (and (< b u) (< u a) (< a v)) (and (< v a) (< a u) (< u b)))))
(not $x64)))
(check-sat)

; G03_tail_swap_covers   expected unsat
(reset)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun u () Int)
(declare-fun a () Int)
(declare-fun v () Int)
(declare-fun b () Int)
(declare-fun h () Int)
(declare-fun l () Int)
(assert
 (or (and (<= u a) (<= a v)) (and (<= v a) (<= a u))))
(assert
 (or (and (<= a u) (<= u b)) (and (<= b u) (<= u a))))
(assert
 (let (($x602 (and (<= l b) (<= b h))))
(let (($x174 (not (and (<= l a) (<= a h)))))
(let (($x634 (=> (and (not (and (<= l u) (<= u h))) $x602) (and $x174 $x602))))
(let (($x238 (and (<= l v) (<= v h))))
(let (($x112 (not (and (<= l u) (<= u h)))))
(let (($x425 (and (=> (and $x174 $x238) (and $x112 $x238)) $x634)))
(not $x425))))))))
(check-sat)

; G04_open_outside   expected unsat
(reset)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun w () Int)
(declare-fun u () Int)
(declare-fun v () Int)
(assert
 (< u w))
(assert
 (< w v))
(assert
 (let (($x185 (and (<= u w) (<= w v))))
(let (($x225 (<= w u)))
(let (($x292 (<= v w)))
(let (($x629 (and $x292 $x225)))
(let (($x110 (and (or $x185 $x629) (or $x629 $x185) (and (distinct u w) true) (and (distinct v w) true))))
(not $x110)))))))
(check-sat)

; G05_open_preserves_origin   expected unsat
(reset)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun v () Int)
(declare-fun w () Int)
(declare-fun tail () Int)
(declare-fun h () Int)
(declare-fun l () Int)
(assert
 (and (distinct w v) true))
(assert
 (and (distinct tail v) true))
(assert
 (let (($x413 (and (<= l v) (<= v h))))
 (let (($x580 (or (and (<= tail w) (<= w v)) (and (<= v w) (<= w tail)))))
 (let ((?x720 (ite $x580 w tail)))
 (let (($x222 (not (and (<= l ?x720) (<= ?x720 h)))))
 (and $x222 $x413))))))
(assert
 (let (($x413 (and (<= l v) (<= v h))))
(let (($x199 (and (not (and (<= l tail) (<= tail h))) $x413)))
(not $x199))))
(check-sat)

; G06_prune_degree   expected unsat
(reset)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun d () Int)
(assert
 (>= d 0))
(assert
 (<= d 1))
(assert
 (and (distinct d 0) true))
(assert
 (let (($x604 (= d 1)))
(not $x604)))
(check-sat)

; G07_cycle_backward_step   expected unsat
(reset)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun dist () Int)
(declare-fun distp () Int)
(assert
 (>= dist 1))
(assert
 (>= distp 0))
(assert
 (let (($x635 (= distp 0)))
 (let (($x601 (= dist 1)))
 (let (($x322 (and $x601 $x635)))
 (or $x322 (and (> dist 1) (= distp (- dist 1))))))))
(assert
 (let (($x332 (< distp dist)))
(not $x332)))
(check-sat)

; G08_single_incoming   expected unsat
(reset)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun new_child () Bool)
(declare-fun old_removed () Bool)
(declare-fun root () Bool)
(assert
 (= old_removed new_child))
(assert
 (let (($x470 (not new_child)))
 (=> root $x470)))
(assert
 (let ((?x476 (ite root 0 1)))
(let ((?x421 (ite new_child 1 0)))
(let ((?x624 (ite (and (not root) (not old_removed)) 1 0)))
(let (($x510 (= (+ ?x624 ?x421) ?x476)))
(not $x510))))))
(check-sat)

; G09_glue_rank   expected unsat
(reset)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun dv () Int)
(declare-fun dp () Int)
(declare-fun kv () Int)
(declare-fun kp () Int)
(declare-fun hv () Int)
(declare-fun hp () Int)
(declare-fun root_moved () Bool)
(declare-fun inside () Bool)
(declare-fun moved () Bool)
(assert
 (>= dv 0))
(assert
 (>= dp 0))
(assert
 (>= kv 0))
(assert
 (>= kp 0))
(assert
 (>= hv 0))
(assert
 (>= hp 0))
(assert
 (let (($x58 (= dp kv)))
 (let (($x306 (= hv 1)))
 (let (($x589 (< kv dv)))
 (let (($x373 (not inside)))
 (let (($x249 (and moved $x373 $x589 $x306 $x58 (ite root_moved (< kp dp) (and (= kp dp) (= hp 0))))))
 (let (($x721 (= kp kv)))
 (let (($x366 (>= hv 2)))
 (let (($x449 (= hv 0)))
 (let (($x577 (= kv dv)))
 (let (($x133 (not moved)))
 (or (and $x133 $x577 $x449 (< dp dv) (<= kp dp)) (and moved inside $x589 $x366 $x721 (= hp (- hv 1))) $x249))))))))))))
(assert
 (let (($x497 (or (< kp kv) (and (= kp kv) (< hp hv)))))
(not $x497)))
(check-sat)

; G10_minimum_unreachable   expected unsat
(reset)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun nonroot () Bool)
(declare-fun hv () Int)
(declare-fun hp () Int)
(declare-fun kv () Int)
(declare-fun kp () Int)
(declare-fun reached () Bool)
(declare-fun reached_p () Bool)
(assert
 nonroot)
(assert
 (let (($x497 (or (< kp kv) (and (= kp kv) (< hp hv)))))
 (=> nonroot $x497)))
(assert
 (=> reached_p reached))
(assert
 (let (($x497 (or (< kp kv) (and (= kp kv) (< hp hv)))))
 (let (($x612 (not $x497)))
 (let (($x451 (not reached_p)))
 (=> $x451 $x612)))))
(assert
 (not reached))
(check-sat)

; G11_old_depth_alone_fails   expected sat
(reset)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun dv () Int)
(declare-fun dp () Int)
(declare-fun kv () Int)
(declare-fun kp () Int)
(declare-fun hv () Int)
(declare-fun hp () Int)
(declare-fun root_moved () Bool)
(declare-fun inside () Bool)
(declare-fun moved () Bool)
(assert
 (>= dv 0))
(assert
 (>= dp 0))
(assert
 (>= kv 0))
(assert
 (>= kp 0))
(assert
 (>= hv 0))
(assert
 (>= hp 0))
(assert
 (let (($x58 (= dp kv)))
 (let (($x306 (= hv 1)))
 (let (($x589 (< kv dv)))
 (let (($x373 (not inside)))
 (let (($x249 (and moved $x373 $x589 $x306 $x58 (ite root_moved (< kp dp) (and (= kp dp) (= hp 0))))))
 (let (($x721 (= kp kv)))
 (let (($x366 (>= hv 2)))
 (let (($x428 (< dp dv)))
 (let (($x449 (= hv 0)))
 (let (($x577 (= kv dv)))
 (let (($x133 (not moved)))
 (or (and $x133 $x577 $x449 $x428 (<= kp dp)) (and moved inside $x589 $x366 $x721 (= hp (- hv 1))) $x249)))))))))))))
(assert
 moved)
(assert
 inside)
(assert
 (let (($x428 (< dp dv)))
(not $x428)))
(check-sat)

; G12_nested_root   expected unsat
(reset)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun dv () Int)
(declare-fun dp () Int)
(declare-fun kv () Int)
(declare-fun kp () Int)
(declare-fun hv () Int)
(declare-fun hp () Int)
(declare-fun root_moved () Bool)
(declare-fun inside () Bool)
(declare-fun moved () Bool)
(assert
 (>= dv 0))
(assert
 (>= dp 0))
(assert
 (>= kv 0))
(assert
 (>= kp 0))
(assert
 (>= hv 0))
(assert
 (>= hp 0))
(assert
 (let (($x58 (= dp kv)))
 (let (($x306 (= hv 1)))
 (let (($x589 (< kv dv)))
 (let (($x373 (not inside)))
 (let (($x249 (and moved $x373 $x589 $x306 $x58 (ite root_moved (< kp dp) (and (= kp dp) (= hp 0))))))
 (let (($x721 (= kp kv)))
 (let (($x366 (>= hv 2)))
 (let (($x449 (= hv 0)))
 (let (($x577 (= kv dv)))
 (let (($x133 (not moved)))
 (or (and $x133 $x577 $x449 (< dp dv) (<= kp dp)) (and moved inside $x589 $x366 $x721 (= hp (- hv 1))) $x249))))))))))))
(assert
 moved)
(assert
 (not inside))
(assert
 root_moved)
(assert
 (let (($x587 (< kp kv)))
(not $x587)))
(check-sat)

; G13_non_crossing_interval   expected unsat
(reset)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun h () Int)
(declare-fun l () Int)
(declare-fun a () Int)
(declare-fun u () Int)
(declare-fun v () Int)
(declare-fun b () Int)
(assert
 (<= l h))
(assert
 (< u a))
(assert
 (< a v))
(assert
 (< v b))
(assert
 (and (<= l u) (<= u h)))
(assert
 (and (<= l v) (<= v h)))
(assert
 (let (($x329 (and (<= l a) (<= a h))))
(not $x329)))
(check-sat)

; G14_alternating_endpoints   expected unsat
(reset)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun h () Int)
(declare-fun l () Int)
(declare-fun v () Int)
(declare-fun u () Int)
(assert
 (< l h))
(assert
 (< u v))
(assert
 (and (distinct l h u v) true))
(assert
 (let (($x423 (<= u h)))
 (let (($x527 (and $x423 (<= h v))))
 (let (($x488 (<= l v)))
 (let (($x560 (and (<= u l) $x488)))
 (or $x560 $x527))))))
(assert
 (let (($x488 (<= l v)))
 (let (($x320 (and $x488 (<= v h))))
 (let (($x423 (<= u h)))
 (let (($x463 (and (<= l u) $x423)))
 (or $x463 $x320))))))
(assert
 (let (($x390 (or (and (< l u) (< u h) (< h v)) (and (< u l) (< l v) (< v h)))))
(not $x390)))
(check-sat)

; P01_harmonic_drop   expected unsat
(reset)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun c () Real)
(declare-fun m () Int)
(declare-fun t () Int)
(assert
 (>= c 0.0))
(assert
 (>= m 1))
(assert
 (<= m 2))
(assert
 (>= t 0))
(assert
 (<= t m))
(assert
 (let (($x268 (= m 1)))
(let ((?x148 (ite (= (- m t) 2) (/ 3.0 2.0) (ite (= (- m t) 1) 1.0 0.0))))
(let ((?x552 (ite $x268 1.0 0.0)))
(let (($x529 (= m 2)))
(let ((?x452 (ite $x529 (/ 3.0 2.0) ?x552)))
(let (($x593 (>= (* (- ?x452 ?x148) c) (ite $x268 (* (to_real t) c) (* (* (/ 1.0 2.0) (to_real t)) c)))))
(not $x593))))))))
(check-sat)

; P02_pair_bonus   expected unsat
(reset)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun c () Real)
(declare-fun m () Int)
(declare-fun t () Int)
(assert
 (>= c 0.0))
(assert
 (= m 2))
(assert
 (= t 2))
(assert
 (let ((?x148 (ite (= (- m t) 2) (/ 3.0 2.0) (ite (= (- m t) 1) 1.0 0.0))))
(let (($x268 (= m 1)))
(let ((?x552 (ite $x268 1.0 0.0)))
(let (($x529 (= m 2)))
(let ((?x452 (ite $x529 (/ 3.0 2.0) ?x552)))
(let (($x388 (= (* (- ?x452 ?x148) c) (+ (* (* (to_real t) (/ 1.0 2.0)) c) (* (/ 1.0 2.0) c)))))
(not $x388))))))))
(check-sat)

; P03_new_copy   expected unsat
(reset)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun c () Real)
(declare-fun k () Int)
(assert
 (>= c 0.0))
(assert
 (>= k 0))
(assert
 (<= k 2))
(assert
 (let ((?x351 (* (/ 3.0 2.0) c)))
(let (($x531 (<= (* (ite (= k 2) (/ 3.0 2.0) (ite (= k 1) 1.0 0.0)) c) ?x351)))
(not $x531))))
(check-sat)

; P04_normalizing   expected unsat
(reset)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun c () Real)
(declare-fun k () Int)
(declare-fun m () Int)
(assert
 (>= c 0.0))
(assert
 (>= m k))
(assert
 (>= k 0))
(assert
 (<= m 2))
(assert
 (let (($x174 (= m 1)))
(let ((?x182 (ite $x174 1.0 0.0)))
(let (($x364 (= m 2)))
(let ((?x35 (ite $x364 (/ 3.0 2.0) ?x182)))
(let ((?x299 (* ?x35 c)))
(let (($x420 (<= (* (ite (= k 2) (/ 3.0 2.0) (ite (= k 1) 1.0 0.0)) c) ?x299)))
(not $x420))))))))
(check-sat)

; P05_sum_induction   expected unsat
(reset)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun c () Real)
(declare-fun m () Int)
(declare-fun old () Real)
(declare-fun phi () Real)
(assert
 (>= c 0.0))
(assert
 (>= m 1))
(assert
 (<= m 2))
(assert
 (>= old 0.0))
(assert
 (<= old phi))
(assert
 (let ((?x252 (* (/ 3.0 2.0) old)))
 (<= phi ?x252)))
(assert
 (let (($x174 (= m 1)))
(let ((?x182 (ite $x174 1.0 0.0)))
(let (($x364 (= m 2)))
(let ((?x35 (ite $x364 (/ 3.0 2.0) ?x182)))
(let ((?x299 (* ?x35 c)))
(let ((?x95 (+ phi ?x299)))
(let (($x334 (and (<= (+ old c) ?x95) (<= ?x95 (* (/ 3.0 2.0) (+ old c))) (= (* (ite $x174 c (* (/ 1.0 2.0) c)) (to_real m)) c))))
(not $x334)))))))))
(check-sat)

; P06_one_round   expected unsat
(reset)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun pay () Real)
(declare-fun w () Real)
(declare-fun old () Real)
(declare-fun new () Real)
(declare-fun gain () Real)
(assert
 (>= pay 0.0))
(assert
 (let ((?x531 (* (/ 3.0 2.0) pay)))
 (let ((?x433 (- old w)))
 (let ((?x84 (+ ?x433 ?x531)))
 (<= new ?x84)))))
(assert
 (let ((?x531 (* (/ 3.0 2.0) pay)))
 (let ((?x455 (- w ?x531)))
 (= gain ?x455))))
(assert
 (let (($x207 (<= new (- old gain))))
(not $x207)))
(check-sat)

; P07_argmax_scaling   expected unsat
(reset)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun pay () Real)
(declare-fun w () Real)
(declare-fun gain () Real)
(assert
 (let ((?x531 (* (/ 3.0 2.0) pay)))
 (let ((?x455 (- w ?x531)))
 (= gain ?x455))))
(assert
 (let ((?x623 (* (/ 2.0 3.0) gain)))
(let (($x302 (= ?x623 (- (* (/ 2.0 3.0) w) pay))))
(not $x302))))
(check-sat)

; P08_good_gain   expected unsat
(reset)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun c () Real)
(declare-fun opt () Real)
(declare-fun eps () Real)
(declare-fun loss () Real)
(declare-fun pay () Real)
(declare-fun total () Real)
(assert
 (>= c 0.0))
(assert
 (>= opt 0.0))
(assert
 (> eps 0.0))
(assert
 (let ((?x283 (* eps c)))
 (let ((?x58 (/ ?x283 10.0)))
 (<= loss ?x58))))
(assert
 (let ((?x542 (/ eps 10.0)))
 (let ((?x117 (+ 1.0 ?x542)))
 (let ((?x246 (* ?x117 opt)))
 (<= pay ?x246)))))
(assert
 (let ((?x531 (* (/ 3.0 2.0) pay)))
 (let ((?x266 (- c loss)))
 (let ((?x587 (- ?x266 ?x531)))
 (>= total ?x587)))))
(assert
 (let ((?x334 (- (* (- 1.0 (/ eps 10.0)) c) (* (* (/ 3.0 2.0) (+ 1.0 (/ eps 10.0))) opt))))
(let (($x406 (>= total ?x334)))
(not $x406))))
(check-sat)

; P09_representatives_stop   expected unsat
(reset)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun size () Real)
(declare-fun count () Real)
(declare-fun g () Real)
(declare-fun total () Real)
(declare-fun phi () Real)
(declare-fun eps () Real)
(assert
 (>= size 1.0))
(assert
 (>= count 0.0))
(assert
 (<= count size))
(assert
 (>= g 0.0))
(assert
 (let ((?x635 (* count g)))
 (<= total ?x635)))
(assert
 (let ((?x519 (* eps phi)))
 (let ((?x336 (/ ?x519 10.0)))
 (let ((?x428 (* size g)))
 (<= ?x428 ?x336)))))
(assert
 (let ((?x519 (* eps phi)))
(let ((?x336 (/ ?x519 10.0)))
(let (($x209 (<= total ?x336)))
(not $x209)))))
(check-sat)

; P10_final_ratio   expected unsat
(reset)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun eps () Real)
(declare-fun opt () Real)
(declare-fun c () Real)
(declare-fun phi () Real)
(declare-fun loss () Real)
(declare-fun pay () Real)
(declare-fun total () Real)
(declare-fun upper () Real)
(assert
 (> eps 0.0))
(assert
 (<= eps 1.0))
(assert
 (>= opt 0.0))
(assert
 (>= c 0.0))
(assert
 (>= phi c))
(assert
 (let ((?x87 (* (/ 3.0 2.0) c)))
 (<= phi ?x87)))
(assert
 (let ((?x239 (* eps c)))
 (let ((?x557 (/ ?x239 10.0)))
 (<= loss ?x557))))
(assert
 (let ((?x148 (+ 1.0 (/ eps 10.0))))
 (let ((?x508 (* ?x148 opt)))
 (<= pay ?x508))))
(assert
 (let ((?x445 (* (/ 3.0 2.0) pay)))
 (let ((?x620 (- c loss)))
 (let ((?x109 (- ?x620 ?x445)))
 (>= total ?x109)))))
(assert
 (let ((?x519 (* eps phi)))
 (let ((?x336 (/ ?x519 10.0)))
 (<= total ?x336))))
(assert
 (>= upper 0.0))
(assert
 (<= upper c))
(assert
 (let (($x502 (<= (* (- 1.0 (/ eps 4.0)) c) (* (* (/ 3.0 2.0) (+ 1.0 (/ eps 10.0))) opt))))
(let (($x429 (and (> (- 1.0 (/ eps 4.0)) 0.0) $x502 (<= upper (* (+ (/ 3.0 2.0) (* (/ 7.0 10.0) eps)) opt)) (<= upper (* (+ (/ 3.0 2.0) eps) opt)))))
(not $x429))))
(check-sat)

; P11_zero_opt   expected unsat
(reset)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun c () Real)
(declare-fun phi () Real)
(declare-fun opt () Real)
(assert
 (>= c 0.0))
(assert
 (<= c phi))
(assert
 (<= phi (* 2.0 opt)))
(assert
 (= opt 0.0))
(assert
 (let (($x27 (= c 0.0)))
(not $x27)))
(check-sat)

; P12_progress_step   expected unsat
(reset)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun size () Real)
(declare-fun eps () Real)
(declare-fun opt () Real)
(declare-fun old () Real)
(declare-fun gain () Real)
(declare-fun new () Real)
(assert
 (>= size 1.0))
(assert
 (> eps 0.0))
(assert
 (<= eps 1.0))
(assert
 (> opt 0.0))
(assert
 (>= old opt))
(assert
 (let ((?x87 (* eps old)))
 (let ((?x309 (/ ?x87 10.0)))
 (let ((?x511 (* gain size)))
 (> ?x511 ?x309)))))
(assert
 (let ((?x591 (- old gain)))
 (<= new ?x591)))
(assert
 (let ((?x35 (* eps opt)))
(let ((?x24 (/ ?x35 10.0)))
(let ((?x584 (- old new)))
(let ((?x524 (* ?x584 size)))
(let (($x455 (> ?x524 ?x24)))
(not $x455)))))))
(check-sat)

; P13_progress_induction   expected unsat
(reset)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun size () Real)
(declare-fun eps () Real)
(declare-fun opt () Real)
(declare-fun steps () Real)
(declare-fun old () Real)
(declare-fun phi () Real)
(declare-fun new () Real)
(assert
 (> size 0.0))
(assert
 (> eps 0.0))
(assert
 (> opt 0.0))
(assert
 (>= steps 0.0))
(assert
 (let ((?x427 (* steps eps)))
 (let ((?x302 (* ?x427 opt)))
 (let ((?x204 (/ ?x302 10.0)))
 (let ((?x179 (- phi old)))
 (let ((?x719 (* ?x179 size)))
 (>= ?x719 ?x204)))))))
(assert
 (let ((?x35 (* eps opt)))
 (let ((?x24 (/ ?x35 10.0)))
 (let ((?x584 (- old new)))
 (let ((?x524 (* ?x584 size)))
 (> ?x524 ?x24))))))
(assert
 (let ((?x13 (+ steps 1.0)))
(let ((?x411 (* ?x13 eps)))
(let ((?x570 (* ?x411 opt)))
(let ((?x270 (/ ?x570 10.0)))
(let ((?x29 (- phi new)))
(let ((?x631 (* ?x29 size)))
(let (($x94 (> ?x631 ?x270)))
(not $x94)))))))))
(check-sat)

; P14_total_rounds   expected unsat
(reset)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun size () Real)
(declare-fun eps () Real)
(declare-fun opt () Real)
(declare-fun steps () Real)
(declare-fun phi () Real)
(declare-fun new () Real)
(assert
 (> size 0.0))
(assert
 (> eps 0.0))
(assert
 (> opt 0.0))
(assert
 (>= steps 0.0))
(assert
 (<= phi (* 2.0 opt)))
(assert
 (>= new opt))
(assert
 (let ((?x427 (* steps eps)))
 (let ((?x302 (* ?x427 opt)))
 (let ((?x204 (/ ?x302 10.0)))
 (let ((?x29 (- phi new)))
 (let ((?x631 (* ?x29 size)))
 (>= ?x631 ?x204)))))))
(assert
 (let ((?x427 (* steps eps)))
(let (($x332 (<= ?x427 (* 10.0 size))))
(not $x332))))
(check-sat)

; P15_loose_stopping_fails   expected sat
(reset)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun eps () Real)
(declare-fun opt () Real)
(declare-fun c () Real)
(declare-fun phi () Real)
(declare-fun total () Real)
(assert
 (= (/ 1.0 10.0) eps))
(assert
 (= opt 1.0))
(assert
 (> c 0.0))
(assert
 (<= c phi))
(assert
 (let ((?x422 (* (/ 3.0 2.0) c)))
 (<= phi ?x422)))
(assert
 (let ((?x313 (* (/ 3.0 2.0) opt)))
 (let ((?x17 (- c ?x313)))
 (>= total ?x17))))
(assert
 (let ((?x469 (/ phi 3.0)))
 (<= total ?x469)))
(assert
 (let (($x303 (<= c (* (+ (/ 3.0 2.0) eps) opt))))
(not $x303)))
(check-sat)

; T01_parameters   expected unsat
(reset)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun t () Real)
(declare-fun price () Real)
(assert
 (>= t 5.0))
(assert
 (let ((?x103 (* (/ 3.0 2.0) t)))
 (let ((?x510 (- ?x103 1.0)))
 (let ((?x126 (* price t)))
 (= ?x126 ?x510)))))
(assert
 (let (($x361 (and (> price 1.0) (> (/ 3.0 2.0) price) (> (* (- t 1.0) price) t))))
(not $x361)))
(check-sat)

; T02_no_spokes   expected unsat
(reset)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun t () Real)
(declare-fun price () Real)
(declare-fun b () Real)
(declare-fun n_path () Real)
(declare-fun cost () Real)
(assert
 (>= t 5.0))
(assert
 (let ((?x103 (* (/ 3.0 2.0) t)))
 (let ((?x510 (- ?x103 1.0)))
 (let ((?x126 (* price t)))
 (= ?x126 ?x510)))))
(assert
 (>= b 0.0))
(assert
 (>= n_path b))
(assert
 (let ((?x474 (* price n_path)))
 (= cost ?x474)))
(assert
 (let (($x489 (>= cost (* price b))))
(not $x489)))
(check-sat)

; T03_spokes_present   expected unsat
(reset)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun t () Real)
(declare-fun price () Real)
(declare-fun b () Real)
(declare-fun n_path () Real)
(declare-fun n_star () Real)
(declare-fun cost () Real)
(assert
 (>= t 5.0))
(assert
 (let ((?x103 (* (/ 3.0 2.0) t)))
 (let ((?x510 (- ?x103 1.0)))
 (let ((?x126 (* price t)))
 (= ?x126 ?x510)))))
(assert
 (>= b 0.0))
(assert
 (>= n_path 0.0))
(assert
 (>= n_star 1.0))
(assert
 (let ((?x594 (+ b 1.0)))
 (let ((?x369 (+ n_path n_star)))
 (>= ?x369 ?x594))))
(assert
 (let ((?x366 (+ (* price n_path) n_star)))
 (= cost ?x366)))
(assert
 (let ((?x594 (+ b 1.0)))
(let (($x604 (>= cost ?x594)))
(not $x604))))
(check-sat)

; T04_full_opt   expected unsat
(reset)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun t () Real)
(declare-fun price () Real)
(declare-fun b () Real)
(declare-fun cost () Real)
(assert
 (>= t 5.0))
(assert
 (let ((?x103 (* (/ 3.0 2.0) t)))
 (let ((?x510 (- ?x103 1.0)))
 (let ((?x126 (* price t)))
 (= ?x126 ?x510)))))
(assert
 (let ((?x29 (- t 1.0)))
 (= b ?x29)))
(assert
 (let ((?x594 (+ b 1.0)))
 (let ((?x324 (* b price)))
 (= cost (ite (<= ?x324 ?x594) ?x324 ?x594)))))
(assert
 (let (($x247 (= cost t)))
(not $x247)))
(check-sat)

; T05_no_positive_exchange   expected unsat
(reset)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun t () Real)
(declare-fun price () Real)
(declare-fun b () Real)
(declare-fun d () Real)
(declare-fun g () Real)
(assert
 (>= t 5.0))
(assert
 (let ((?x103 (* (/ 3.0 2.0) t)))
 (let ((?x510 (- ?x103 1.0)))
 (let ((?x126 (* price t)))
 (= ?x126 ?x510)))))
(assert
 (>= b 0.0))
(assert
 (let ((?x594 (+ b 1.0)))
 (let ((?x312 (* price b)))
 (let ((?x439 (ite (<= ?x312 ?x594) ?x312 ?x594)))
 (>= d ?x439)))))
(assert
 (let ((?x105 (* (/ 3.0 2.0) d)))
 (let ((?x312 (* price b)))
 (let ((?x623 (- ?x312 ?x105)))
 (= g ?x623)))))
(assert
 (let ((?x526 (* g t)))
(let (($x13 (<= ?x526 (- b))))
(not $x13))))
(check-sat)

; T06_no_double_singleton   expected unsat
(reset)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun i () Int)
(declare-fun u () Int)
(declare-fun v () Int)
(declare-fun x () Int)
(declare-fun y () Int)
(assert
 (>= i 1))
(assert
 (let (($x380 (>= v 1)))
 (and $x380 (and (distinct v u) true) (or (= v i) (= v (- i 1))) (=> (> i 1) (and (<= (- i 1) u) (<= u i))))))
(assert
 (let (($x368 (>= y 1)))
 (and $x368 (and (distinct y x) true) (or (= y i) (= y (- i 1))) (=> (> i 1) (and (<= (- i 1) x) (<= x i))))))
(assert
 (let (($x613 (= v x)))
 (let (($x361 (= u y)))
 (let (($x82 (and $x361 $x613)))
 (not $x82)))))
(assert
 (let (($x485 (= v y)))
(not $x485)))
(check-sat)

; T07_copy_budget   expected unsat
(reset)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun t () Real)
(declare-fun price () Real)
(declare-fun sz () Int)
(declare-fun one () Int)
(assert
 (>= t 5.0))
(assert
 (let ((?x103 (* (/ 3.0 2.0) t)))
 (let ((?x510 (- ?x103 1.0)))
 (let ((?x126 (* price t)))
 (= ?x126 ?x510)))))
(assert
 (>= sz 1))
(assert
 (<= sz 2))
(assert
 (>= one 0))
(assert
 (<= one 1))
(assert
 (let ((?x453 (* (/ 3.0 2.0) price)))
(let (($x534 (= sz 1)))
(let ((?x318 (ite $x534 price ?x453)))
(let ((?x239 (to_real one)))
(let ((?x615 (* ?x239 price)))
(let (($x495 (and (<= (+ ?x615 (/ (* (to_real (- sz one)) price) 2.0)) ?x318) (<= (* (to_real sz) (/ 3.0 4.0)) (ite $x534 1.0 (/ 3.0 2.0))) (> (/ 3.0 4.0) (/ price 2.0)))))
(not $x495))))))))
(check-sat)

; T08_star_forces_increase   expected unsat
(reset)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun t () Real)
(declare-fun price () Real)
(declare-fun arcs () Real)
(declare-fun singles () Real)
(declare-fun star () Real)
(declare-fun inc () Real)
(declare-fun phi () Real)
(assert
 (>= t 5.0))
(assert
 (let ((?x103 (* (/ 3.0 2.0) t)))
 (let ((?x510 (- ?x103 1.0)))
 (let ((?x126 (* price t)))
 (= ?x126 ?x510)))))
(assert
 (let ((?x8 (- t 1.0)))
 (= arcs ?x8)))
(assert
 (>= singles 0.0))
(assert
 (<= singles arcs))
(assert
 (>= star 0.0))
(assert
 (let ((?x404 (- arcs singles)))
 (let ((?x329 (* 2.0 ?x404)))
 (>= inc ?x329))))
(assert
 (>= inc star))
(assert
 (let ((?x513 (* (/ 3.0 4.0) star)))
 (let ((?x241 (- inc star)))
 (let ((?x21 (* price ?x241)))
 (let ((?x292 (/ ?x21 2.0)))
 (let ((?x104 (* price singles)))
 (let ((?x284 (+ ?x104 ?x292)))
 (let ((?x451 (+ ?x284 ?x513)))
 (>= phi ?x451)))))))))
(assert
 (let (($x324 (and (>= phi (* price (- t 1.0))) (=> (> star 0.0) (> phi (* price (- t 1.0)))))))
(not $x324)))
(check-sat)

; T09_gap_rate   expected unsat
(reset)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun t () Real)
(declare-fun price () Real)
(declare-fun ratio () Real)
(assert
 (>= t 5.0))
(assert
 (let ((?x103 (* (/ 3.0 2.0) t)))
 (let ((?x510 (- ?x103 1.0)))
 (let ((?x126 (* price t)))
 (= ?x126 ?x510)))))
(assert
 (let ((?x8 (- t 1.0)))
 (let ((?x323 (* price ?x8)))
 (let ((?x35 (* ratio t)))
 (= ?x35 ?x323)))))
(assert
 (let (($x720 (and (= (* (* (- (/ 3.0 2.0) ratio) t) t) (- (* (/ 5.0 2.0) t) 1.0)) (> (/ 3.0 2.0) ratio) (> (/ 5.0 2.0) (* (- (/ 3.0 2.0) ratio) t)))))
(not $x720)))
(check-sat)

; T10_arbitrary_delta   expected unsat
(reset)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun t () Real)
(declare-fun price () Real)
(declare-fun delta () Real)
(declare-fun ratio () Real)
(assert
 (>= t 5.0))
(assert
 (let ((?x103 (* (/ 3.0 2.0) t)))
 (let ((?x510 (- ?x103 1.0)))
 (let ((?x126 (* price t)))
 (= ?x126 ?x510)))))
(assert
 (> delta 0.0))
(assert
 (let ((?x721 (* t delta)))
 (< (/ 5.0 2.0) ?x721)))
(assert
 (let ((?x8 (- t 1.0)))
 (let ((?x323 (* price ?x8)))
 (let ((?x35 (* ratio t)))
 (= ?x35 ?x323)))))
(assert
 (let ((?x352 (- (/ 3.0 2.0) delta)))
(let (($x47 (> ratio ?x352)))
(not $x47))))
(check-sat)

; T11_component_sum_step   expected unsat
(reset)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun z1 () Int)
(declare-fun z0 () Int)
(declare-fun k () Int)
(declare-fun r () Int)
(declare-fun st () Int)
(declare-fun e () Int)
(assert
 (>= z0 z1))
(assert
 (>= k 1))
(assert
 (>= r 0))
(assert
 (let ((?x442 (- k 1)))
 (<= r ?x442)))
(assert
 (let ((?x442 (- k 1)))
 (let ((?x446 (+ ?x442 st)))
 (>= e ?x446))))
(assert
 (>= st 0))
(assert
 (<= st 1))
(assert
 (let (($x18 (>= (+ z0 e) (+ (+ z1 r) st))))
(not $x18)))
(check-sat)

; D01_top_membership   expected unsat
(reset)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun seen2 () Bool)
(declare-fun seen1 () Bool)
(declare-fun seen_a () Bool)
(declare-fun sameTopA () Bool)
(declare-fun sameTopB () Bool)
(assert
 (let (($x84 (or seen1 seen2)))
 (= seen_a $x84)))
(assert
 (=> seen1 sameTopA))
(assert
 (=> seen2 sameTopB))
(assert
 (let (($x466 (= seen_a (or (and seen1 sameTopA) (and seen2 sameTopB)))))
(not $x466)))
(check-sat)

; D02_deepest   expected unsat
(reset)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun d2 () Int)
(declare-fun d1 () Int)
(declare-fun seen1 () Bool)
(assert
 (>= d1 d2))
(assert
 (let (($x222 (<= d1 d2)))
 (=> seen1 $x222)))
(assert
 (let (($x96 (= d1 d2)))
(let (($x139 (=> seen1 $x96)))
(not $x139))))
(check-sat)

; D03_hull_test   expected unsat
(reset)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun h () Int)
(declare-fun l () Int)
(declare-fun j () Int)
(declare-fun i () Int)
(declare-fun y () Int)
(declare-fun x () Int)
(assert
 (<= l h))
(assert
 (<= i j))
(assert
 (<= x y))
(assert
 (let (($x8 (and (and (<= x l) (<= l y)) (and (<= x h) (<= h y)) (and (<= x i) (<= i y)) (and (<= x j) (<= j y)))))
(let (($x305 (and (<= x (ite (> h j) h j)) (<= (ite (> h j) h j) y))))
(let (($x427 (and (<= x (ite (< l i) l i)) (<= (ite (< l i) l i) y))))
(let (($x35 (= (and $x427 $x305) $x8)))
(not $x35))))))
(check-sat)

; D04_exact_restrictions   expected unsat
(reset)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun touch1 () Bool)
(declare-fun left () Bool)
(declare-fun touch2 () Bool)
(declare-fun right () Bool)
(assert
 (=> left touch1))
(assert
 (=> right touch2))
(assert
 (let (($x528 (and right touch1)))
 (let (($x482 (and left touch2)))
 (= $x482 $x528))))
(assert
 (let (($x106 (or left right)))
(let (($x189 (and $x106 touch2)))
(let (($x191 (= right $x189)))
(let (($x117 (and $x106 touch1)))
(let (($x350 (= left $x117)))
(let (($x272 (and $x350 $x191)))
(not $x272))))))))
(check-sat)

; D05_unique_bill   expected unsat
(reset)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun i () Int)
(declare-fun x () Int)
(declare-fun y () Int)
(declare-fun j () Int)
(declare-fun w () Real)
(assert
 (<= x i))
(assert
 (< i y))
(assert
 (let (($x508 (<= j y)))
 (let (($x9 (<= x j)))
 (and $x9 $x508))))
(assert
 (>= w 0.0))
(assert
 (let ((?x401 (+ (ite (and (<= x j) (<= j i)) w 0.0) (ite (and (<= (+ i 1) j) (<= j y)) w 0.0))))
(let (($x24 (= ?x401 w)))
(not $x24))))
(check-sat)

; D06_closed_penalty   expected unsat
(reset)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun w () Real)
(declare-fun seen_b () Bool)
(declare-fun covered () Bool)
(declare-fun seen_a () Bool)
(assert
 (>= w 0.0))
(assert
 (let (($x283 (not seen_b)))
 (= covered $x283)))
(assert
 (let ((?x431 (ite seen_a w 0.0)))
(let ((?x445 (ite (and seen_b seen_a) w 0.0)))
(let ((?x441 (ite (and covered seen_a) w 0.0)))
(let (($x592 (= (+ ?x441 ?x445) ?x431)))
(not $x592))))))
(check-sat)

; D07_omitting_closed_penalty   expected sat
(reset)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun w () Real)
(declare-fun covered () Bool)
(declare-fun seen_a () Bool)
(declare-fun c2 () Real)
(declare-fun c1 () Real)
(assert
 (> w 0.0))
(assert
 covered)
(assert
 seen_a)
(assert
 (let ((?x568 (+ c1 c2)))
(let (($x349 (= ?x568 (- ?x568 (ite (and covered seen_a) w 0.0)))))
(not $x349))))
(check-sat)
