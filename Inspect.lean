module

import OddQueens.Join
import Solution


#print OddQueens.Model.OnLine
#print OddQueens.Model.Coexist
#print OddQueens.Model.A250000
#print OddQueens.P
#print OddQueens.largestRoot
#print OddQueens.D₁
#print OddQueens.P'
#print OddQueens.ξ
#print OddQueens.κ
#print OddQueens.T
#print OddQueens.loss
#print OddQueens.separated
#print OddQueens.BoardTest
#print OddQueens.test
#print OddQueens.Claim
#print RayProof.Parameters
#print RayProof.Entry
#print RayProof.target
#print RayProof.lossAt
#check @RayReal.lower
#check @OddQueens.parameters_iff
#check @OddQueens.scale_spec
#check @OddQueens.entry_iff
#check @OddQueens.target_eq
#check @OddQueens.separated_iff
#check @OddQueens.min_iff
#check @OddQueens.test_iff_board
#check @OddQueens.test_exists_iff
#check @OddQueens.necessary
#check @OddQueens.root_exists
#check @OddQueens.uniform
#check @OddQueens.on_board
#check @OddQueens.main
example : OddQueens.Claim := OddQueens.main
set_option pp.all true in
#print OddQueens.test
set_option pp.all true in
#check @OddQueens.uniform
set_option pp.all true in
#print OddQueens.Model.OnLine
set_option pp.all true in
#print OddQueens.separated
set_option pp.explicit true in
#check @RayReal.lower

#print OddQueens.a
#print OddQueens.DaviesSurplusAt
#check @OddQueens.entry_bound
#check @OddQueens.surplus_of_packing
#check @OddQueens.all_iff_remaining
