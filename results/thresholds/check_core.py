"""Finite mechanical checks of individual implications, not a proof of the paper."""
import ctypes as C
z=C.CDLL("libz3.so.4")
ptr=C.c_void_p
z.Z3_mk_config.restype=ptr
z.Z3_mk_context.argtypes=[ptr]
z.Z3_mk_context.restype=ptr
z.Z3_del_context.argtypes=[ptr]
z.Z3_del_config.argtypes=[ptr]
z.Z3_eval_smtlib2_string.argtypes=[ptr,C.c_char_p]
z.Z3_eval_smtlib2_string.restype=C.c_char_p
z.Z3_get_full_version.restype=C.c_char_p
print('Z3',z.Z3_get_full_version())
def check(name, variables, constraints, goal):
    c=z.Z3_mk_config()
    ctx=z.Z3_mk_context(c)
    z.Z3_del_config(c)
    query="(set-option :timeout 7500) (set-logic QF_NIA) "
    query+=" ".join(f"(declare-const {x} Int)" for x in variables.split())
    query+=f" (assert {constraints}) (check-sat) (assert (not {goal})) (check-sat)"
    res=z.Z3_eval_smtlib2_string(ctx,query.encode()).decode().strip().splitlines()
    z.Z3_del_context(ctx)
    print(name,res)
    if res!=['sat','unsat']:
        raise RuntimeError((name,res))
check('closed-neighborhood radius','x y','true',
 '(= (+ (abs (- x y)) (abs (+ x y))) (* 2 (ite (>= (abs x) (abs y)) (abs x) (abs y))))')
check('uncovered perimeter','m r c','(and (>= m 0) (>= r (+ m 2)) (>= c (+ m 2)))',
 '(>= (- (+ (* 2 r) (* 2 c)) 4 (* 4 m)) 4)')
check('replacement','n m h t dx dy r',
 '(and (>= m 1) (>= t 0) (= h (+ (* 14 m) 2 t)) (> n h) (>= r 0) (>= dy (- (* 4 n) 3 (+ (* 2 m) 2) (* 12 m))) (>= dx (- dy t)) (<= dx (- (* 4 n) 3 r)))',
 '(and (>= n (+ (* 2 m) 3)) (<= r h) (> dx (* 3 (- n 1))))')
check('diagonal/axis','h u v','(and (>= h 0) (<= (abs u) h) (<= (abs v) (* 2 h)))',
 '(and (<= (abs (+ u v)) (* 3 h)) (<= (abs (- u v)) (* 3 h)))')
check('diagonal/diagonal','h u v','(and (>= h 0) (<= (abs u) (* 2 h)) (<= (abs v) (* 2 h)))',
 '(and (<= (abs (+ u v)) (* 4 h)) (<= (abs (- u v)) (* 4 h)))')
check('move to an occupied row','q t n r loss',
 '(and (>= q 2) (>= t 0) (>= r (- q 1)) (> loss t) (<= loss (- (* 4 n) 3 r n (* 2 (- q 1)))))',
 '(>= n (+ q (div t 3) 1))')
check('isolation capacity','n q','(and (>= q 2) (>= n 2))',
 '(= (<= q (+ 1 (* (- n 1) (- n 2)))) (>= (* (- (* 2 n) 3) (- (* 2 n) 3)) (- (* 4 q) 3)))')
check('q feasible','q','(>= q 3)','(>= (+ 1 (* (- q 1) (- q 2))) q)')
check('translation parities','a b','(= (mod a 2) (mod b 2))',
 '(and (= (+ (div (+ a b) 2) (div (- b a) 2)) b) (= (- (div (+ a b) 2) (div (- b a) 2)) a))')
check('gap parity','q p','(and (>= q 1) (>= p 0) (<= p q) (= (mod q 2) 1))',
 '(distinct (- q (* 2 p)) 0)')
check('certificate','b n L old','(and (>= b 1) (>= n (+ b 2)) (> (+ b 1 old) L))','(> (+ (- n 1) old) L)')
check('pruning suffix','r d e','(and (>= r 2) (>= d 0) (>= e d))','(>= (+ (* (- r 1) d) e) (* r d))')
check('three crossings improve the radius','m t dx n r',
 '(and (>= m 1) (>= t 0) (>= r 0) (>= dx (- (* 4 n) 3 (+ (* 14 m) 2 t))) (<= dx (- (* 4 n) 3 r (* 3 m))))',
 '(<= r (+ (* 11 m) 2 t))')
check('revised stabilization threshold','m n t',
 '(and (>= m 1) (>= t 0) (>= n (+ (* 33 m) 7 (* 3 t))))',
 '(and (> n (+ (* 14 m) 2 t)) (>= n (+ (* 3 (+ (* 11 m) 2 t)) 1)))')
