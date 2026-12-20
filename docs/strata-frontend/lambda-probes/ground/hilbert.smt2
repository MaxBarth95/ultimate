(set-logic AUFLIA)(declare-fun lam1 (Int) (Array Int Int))(declare-fun c ((Array Int Int)) Int)(declare-const y Int)(declare-const g (Array Int Int))
(assert (= g (lam1 y)))
(assert (=> (= g (lam1 (c g))) (= (select g 1) (+ (c g) 1))))
(assert (not (= (select g 1) (+ 1 y)))) (assert (= (lam1 (c (lam1 y))) (lam1 y))) (check-sat)(get-value (y (c g)))
