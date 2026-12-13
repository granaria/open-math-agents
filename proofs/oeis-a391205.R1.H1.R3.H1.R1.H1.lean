import OMAReductions.R_oeis_a391205_R1_H1_R3_H1_R1

-- Step oeis-a391205.R1.H1.R3.H1.R1.H1: hypothesis H1 of reduction oeis-a391205.R1.H1.R3.H1.R1
-- Credit: @granaria

namespace OMA.Proof_oeis_a391205_R1_H1_R3_H1_R1_H1

private inductive Tree (α : Type) where
  | leaf : α → Tree α
  | node : Tree α → Tree α → Tree α

private def Tree.lookup : ℕ → ℕ → Tree (List ℕ) → List ℕ
  | 0, _, Tree.leaf v => v
  | _ + 1, _, Tree.leaf v => v
  | 0, _, Tree.node _ _ => []
  | k + 1, idx, Tree.node l r =>
    if Nat.beq (Nat.mod idx 2) 0 then Tree.lookup k (Nat.div idx 2) l
    else Tree.lookup k (Nat.div idx 2) r

private def byMidTree : Tree (List ℕ) :=
  Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf [1,10,100,146,158,159,188,2,20,200,252,33,399,631,661]) (Tree.leaf [156,200,21,2,458])) (Tree.node (Tree.leaf [21,251,3,464,63]) (Tree.leaf []))) (Tree.node (Tree.node (Tree.leaf [123,18,2,214,289,398,63,812]) (Tree.leaf [145,232,2,284,285,350,4,468,58,623])) (Tree.node (Tree.leaf [103,12,330,390,43,53,605,623]) (Tree.leaf [251,350,62])))) (Tree.node (Tree.node (Tree.node (Tree.leaf [106,35,461,80]) (Tree.leaf [])) (Tree.node (Tree.leaf [100,11,12,126,142,21,215,319,632,681]) (Tree.leaf [106,230,24,31,566,56,61,814]))) (Tree.node (Tree.node (Tree.leaf [1,126,15,215,2,25,3,345,35,391,468,50,618,81]) (Tree.leaf [])) (Tree.node (Tree.leaf [123,215,53,984,98]) (Tree.leaf [145,251,316,31,380]))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf [100,10,116,22,39,504,62,661,81]) (Tree.leaf [141,180,21,28,32,391,60,632])) (Tree.node (Tree.leaf [10,142,181,248,319,392,6,631]) (Tree.leaf [15,18,251,811]))) (Tree.node (Tree.node (Tree.leaf [102,1,14,156,22,3,32,345,39,464,631,81]) (Tree.leaf [])) (Tree.node (Tree.leaf [1,142,21,215,231,2,46,53,534]) (Tree.leaf [123,144,31,329,366])))) (Tree.node (Tree.node (Tree.node (Tree.leaf [10,102,109,159,215,38,63]) (Tree.leaf [12,141,15,221,24,391,468,6])) (Tree.node (Tree.leaf [142,180,323,459,53,631,81]) (Tree.leaf [102,15,202,230,46,56,5]))) (Tree.node (Tree.node (Tree.leaf [126,316,398]) (Tree.leaf [])) (Tree.node (Tree.leaf [100,215,251,285]) (Tree.leaf [219,32,3,630])))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf [100,10,1,145,399]) (Tree.leaf [126,152,212])) (Tree.node (Tree.leaf []) (Tree.leaf []))) (Tree.node (Tree.node (Tree.leaf [14,159,23,461,534]) (Tree.leaf [145,350])) (Tree.node (Tree.leaf [159,390,46]) (Tree.leaf [21,230,28,366,380,3,391])))) (Tree.node (Tree.node (Tree.node (Tree.leaf [214,246,333,38]) (Tree.leaf [221,284,285,31,433,4])) (Tree.node (Tree.leaf [10,119,142,220,32,4,464,6,810]) (Tree.leaf [15,158,380,45,468]))) (Tree.node (Tree.node (Tree.leaf [158,251,25,289,49,492,618,984]) (Tree.leaf [])) (Tree.node (Tree.leaf [141,28]) (Tree.leaf []))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf [100,10,200,20,461,504,66]) (Tree.leaf [145,1,158,28,32,984])) (Tree.node (Tree.leaf [101,119,3,398,399,534,810]) (Tree.leaf [380,56,61,631,811]))) (Tree.node (Tree.node (Tree.leaf []) (Tree.leaf [134,158,248,31,36,4,56,631])) (Tree.node (Tree.leaf [103,123,126,141,215,231,319,46,605]) (Tree.leaf [101,123,145,31,329,380,391])))) (Tree.node (Tree.node (Tree.node (Tree.leaf [159,23,332,38,398,461,46]) (Tree.leaf [112,12,285,31,56,631])) (Tree.node (Tree.leaf [4,459,631]) (Tree.leaf [1,316,31,468,566]))) (Tree.node (Tree.node (Tree.leaf [109,1,289,316,398,566]) (Tree.leaf [])) (Tree.node (Tree.leaf [14,145,158,200,458,632,984]) (Tree.leaf []))))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf [100,10,1,159,200,20,203,22,330,469,502,661,8]) (Tree.leaf [112,1,152,21,251,2,34,390,461,618])) (Tree.node (Tree.leaf [10,1,21,2,23,316,618,63]) (Tree.leaf []))) (Tree.node (Tree.node (Tree.leaf [102,188,23,25,3,332,63,68]) (Tree.leaf [102,158,212,22,232,468,800])) (Tree.node (Tree.leaf [12,231,319,459,46,53,624]) (Tree.leaf [123,24,251,350,366,3,391,533])))) (Tree.node (Tree.node (Tree.node (Tree.leaf []) (Tree.leaf [141,14,1,158,285,313,4,458,6])) (Tree.node (Tree.leaf [100,215,220,248,252,3,351,459,53,810]) (Tree.leaf [380,61]))) (Tree.node (Tree.node (Tree.leaf [100,126,156,213,2,251,25,316,345,391,468,50,681]) (Tree.leaf [])) (Tree.node (Tree.leaf [1,215,226,2,251,28,330,468,98]) (Tree.leaf [100,219,245,316,322,628,630]))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf [100,10,11,39,5,504]) (Tree.leaf [158,284,285,468,810])) (Tree.node (Tree.leaf [142,20,32,399,618,631]) (Tree.leaf [106,3,380,433,811]))) (Tree.node (Tree.node (Tree.leaf [10,159,22,25,3,35,39,464,63]) (Tree.leaf [101,10,391,5,660])) (Tree.node (Tree.leaf [123,1,251,319,53,586,605]) (Tree.leaf [329,436,45])))) (Tree.node (Tree.node (Tree.node (Tree.leaf [1,152,215,231,345,38,46,461,63,66,8]) (Tree.leaf [12,15,158,230,4,568,800])) (Tree.node (Tree.leaf [251,323,392,43,46,624,632,810]) (Tree.leaf []))) (Tree.node (Tree.node (Tree.leaf [109,1,14,25,316,39,398,63]) (Tree.leaf [])) (Tree.node (Tree.leaf [158,251,632]) (Tree.leaf [])))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf [116,200,22,399]) (Tree.leaf [145,34,810])) (Tree.node (Tree.leaf [316,810]) (Tree.leaf []))) (Tree.node (Tree.node (Tree.leaf [159,2,25,345,46,464]) (Tree.leaf [145,251,433])) (Tree.node (Tree.leaf [21,50,534,669]) (Tree.leaf [144,21,28,315,366,3,4])))) (Tree.node (Tree.node (Tree.node (Tree.leaf [215,220,252,333,35]) (Tree.leaf [102,141,14,391,463,468,660])) (Tree.node (Tree.leaf [119,12,142,323,459,5,681]) (Tree.leaf [15,2,318,468]))) (Tree.node (Tree.node (Tree.leaf [10,158,219,2,24,289,3,984]) (Tree.leaf [])) (Tree.node (Tree.leaf []) (Tree.leaf [102,219,315,322,329,3,436]))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf [18,200]) (Tree.leaf [212,285,461,632])) (Tree.node (Tree.leaf [100,12,126,2,248,6,681]) (Tree.leaf [145,380,39,61,811]))) (Tree.node (Tree.node (Tree.leaf [102,103,231,251,468,492,534,6,81]) (Tree.leaf [168,245,248,31,350,351,36])) (Tree.node (Tree.leaf [141,215,231,319,53,98,984]) (Tree.leaf [501,811])))) (Tree.node (Tree.node (Tree.node (Tree.leaf [219,231,25,38,39,398,4,461,68,8]) (Tree.leaf [12,145,285,350,433,468])) (Tree.node (Tree.leaf []) (Tree.leaf [251,316,350,46,501,65]))) (Tree.node (Tree.node (Tree.leaf [316,534,566,618,63]) (Tree.leaf [])) (Tree.node (Tree.leaf [158,215,226,251,319,533,632,984]) (Tree.leaf [])))))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf [100,10,1,158,159,200,20,2,22,252,330,8]) (Tree.leaf [226,2,34,3,398,618])) (Tree.node (Tree.leaf [10,1,251,316,464,618,63]) (Tree.leaf []))) (Tree.node (Tree.node (Tree.leaf [102,1,116,18,2,214,35,398,68,812]) (Tree.leaf [12,145,158,232,251,2,284,325])) (Tree.node (Tree.leaf [103,159,248,323,46,624]) (Tree.leaf [15,350,366,391,39,46,501])))) (Tree.node (Tree.node (Tree.node (Tree.leaf [1,145,214,220,285,39,399,66]) (Tree.leaf [141,1,284,285,313,468,60])) (Tree.node (Tree.leaf [142,215,220,248,323,351,392,4,464,53,6]) (Tree.leaf [123,145,230,24]))) (Tree.node (Tree.node (Tree.leaf [10,219,251,25,316,3,345,50,534,618,81]) (Tree.leaf [])) (Tree.node (Tree.leaf [1,215,226,285,330,3,984,98]) (Tree.leaf [113,245,315,316,628,630]))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf [116,124,18,200,20,33,39,629,661,81]) (Tree.leaf [21,28,32,391,810])) (Tree.node (Tree.leaf [101,181,319,399,534]) (Tree.leaf [1,56,811]))) (Tree.node (Tree.node (Tree.leaf [100,123,22,25,46,464,568,631]) (Tree.leaf [])) (Tree.node (Tree.leaf [123,126,142,21,2,319,53,98,984]) (Tree.leaf [11,123,144,31,436,45,811])))) (Tree.node (Tree.node (Tree.node (Tree.leaf [345,492,63,66]) (Tree.leaf [11,325,391])) (Tree.node (Tree.leaf [142,251,31,330,392,398,459,46]) (Tree.leaf [15,16,24,398,46,566]))) (Tree.node (Tree.node (Tree.leaf [14,158,220,251,316,3,39,398,534]) (Tree.leaf [])) (Tree.node (Tree.leaf [200]) (Tree.leaf [158,21,32,436])))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf [100,10,1,145,200,220,33,399,5]) (Tree.leaf [21,618])) (Tree.node (Tree.leaf []) (Tree.leaf []))) (Tree.node (Tree.node (Tree.leaf [109,159,25,398,534,8]) (Tree.leaf [145,251,285,398,5,800])) (Tree.node (Tree.leaf [100,12,159,21,50,586,984]) (Tree.leaf [10,15,21,28,366,3,391,566,660,811])))) (Tree.node (Tree.node (Tree.node (Tree.leaf [145,156,220,23,333,38,492]) (Tree.leaf [14,158,221,24,284,31])) (Tree.node (Tree.leaf [10,32,459,62,681,810]) (Tree.leaf [15,230,2,318,380,39,45,61]))) (Tree.node (Tree.node (Tree.leaf [113,15,156,158,289,330,33,49,534,81]) (Tree.leaf [])) (Tree.node (Tree.leaf [13,141,1,251,285]) (Tree.leaf [102,169,245,251,322,3,630]))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf [116,200,220,246,39,81]) (Tree.leaf [14,1,212,24,28,32,461])) (Tree.node (Tree.leaf [2,246,319,33,398,399]) (Tree.leaf [15,380,46,61,811]))) (Tree.node (Tree.node (Tree.leaf [126,156,24,25,289,3,391,464,492,534,63,81]) (Tree.leaf [248,36])) (Tree.node (Tree.leaf [141,215,231,319,46,53,62,984]) (Tree.leaf [380,391,501])))) (Tree.node (Tree.node (Tree.node (Tree.leaf [100,152,159,188,231,332,39,398,46,63,8]) (Tree.leaf [102,112,285,31,433,631])) (Tree.node (Tree.leaf []) (Tree.leaf [15,251,31,463,46,468]))) (Tree.node (Tree.node (Tree.leaf [14,534]) (Tree.leaf [])) (Tree.node (Tree.leaf [14,158,200,251,398,618,984]) (Tree.leaf []))))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf [1,116,145,200,502,661]) (Tree.leaf [1,158,251,34,632,984])) (Tree.node (Tree.leaf [23,251,618,6,631]) (Tree.leaf []))) (Tree.node (Tree.node (Tree.leaf [102,116,159,2,332,461]) (Tree.leaf [12,284,325,350,631])) (Tree.node (Tree.leaf [11,231,264,390,50,534]) (Tree.leaf [10,380,3,39])))) (Tree.node (Tree.node (Tree.node (Tree.leaf []) (Tree.leaf [158,1,221,4,6])) (Tree.node (Tree.leaf [181,215,248,32,399,5,618,6]) (Tree.leaf [318,9]))) (Tree.node (Tree.node (Tree.leaf [100,156,214,219,251,316,345,984]) (Tree.leaf [])) (Tree.node (Tree.leaf [141,1,215,2,391,533,605]) (Tree.leaf []))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf [100,10,116,200,20,33,504,661]) (Tree.leaf [145,14,158,28,468])) (Tree.node (Tree.leaf [10,142,20,32,3,399,62,810]) (Tree.leaf [106,1,18,3,39,6]))) (Tree.node (Tree.node (Tree.leaf []) (Tree.leaf [158,221,391,4])) (Tree.node (Tree.leaf [123,142,319,53,605]) (Tree.leaf [123,15,436,66])))) (Tree.node (Tree.node (Tree.node (Tree.leaf [101,1,152,345,398,46]) (Tree.leaf [12,141,15,221,31,325,568,631,632])) (Tree.node (Tree.leaf [231,62,624]) (Tree.leaf []))) (Tree.node (Tree.node (Tree.leaf [14,316,39,6,63]) (Tree.leaf [])) (Tree.node (Tree.leaf [14,158,251,285,458]) (Tree.leaf [])))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf [100,10,1,116,200,2,469,504,661,81]) (Tree.leaf [145,21,34,390,43,463,813])) (Tree.node (Tree.leaf [318,319,631]) (Tree.leaf []))) (Tree.node (Tree.node (Tree.leaf [109,2,46,464,631]) (Tree.leaf [101,232,251,3,5,631])) (Tree.node (Tree.leaf [21,215,435,459,46,534,618,63,984]) (Tree.leaf [10,28,366,501])))) (Tree.node (Tree.node (Tree.node (Tree.leaf [102,1,215,345,461,66]) (Tree.leaf [11,141,221,24,468,6])) (Tree.node (Tree.leaf [119,126,1,142,459,464,681]) (Tree.leaf [102,202,2,316,46]))) (Tree.node (Tree.node (Tree.leaf [126,330,33,49,984]) (Tree.leaf [])) (Tree.node (Tree.leaf []) (Tree.leaf [102,251,315,316,322,344,3,630]))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf [1,188,214,246,66]) (Tree.leaf [])) (Tree.node (Tree.leaf [10,110,12,142,2,248,318,351,392,534,6,810]) (Tree.leaf [230,24,313,31,39]))) (Tree.node (Tree.node (Tree.leaf [231,251,25,289,3,39,434,468,50,618,984]) (Tree.leaf [])) (Tree.node (Tree.leaf [123,141,215,605,98,984]) (Tree.leaf [468,630])))) (Tree.node (Tree.node (Tree.node (Tree.leaf [1,123,2,219,39,398,461]) (Tree.leaf [285,350,4,468,568,632,660])) (Tree.node (Tree.leaf [1,248,43,623,624]) (Tree.leaf [102,15,2,316,350,391,501,65]))) (Tree.node (Tree.node (Tree.leaf [11,15,21,251,3,533,534,63]) (Tree.leaf [])) (Tree.node (Tree.leaf [126,14,156,21,226,34,3,458,632,984]) (Tree.leaf []))))))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf [100,10,1,103,146,159,200,20,2,22,252,323]) (Tree.leaf [112,200,2,34,398,618])) (Tree.node (Tree.leaf [251,618]) (Tree.leaf []))) (Tree.node (Tree.node (Tree.leaf [10,116,123,138,188,214,215,398,812]) (Tree.leaf [12,145,284,4,58,623])) (Tree.node (Tree.leaf [103,159,248,330,605]) (Tree.leaf [102,251,366,3,62])))) (Tree.node (Tree.node (Tree.node (Tree.leaf [214,35,39,461,66,80]) (Tree.leaf [])) (Tree.node (Tree.leaf [100,142,215,220,3,392,464,53,6,681]) (Tree.leaf [123,230,31,39]))) (Tree.node (Tree.node (Tree.leaf [10,113,15,156,219,251,3,345,391,39,50,534,618,81]) (Tree.leaf [])) (Tree.node (Tree.leaf [1,215,285,3,98]) (Tree.leaf [219,251,31,366,380,628,630]))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf [1,116,124,469,504,661,81]) (Tree.leaf [141,158,180,21,28,60,632])) (Tree.node (Tree.leaf [101,142,181,319,6,631,810]) (Tree.leaf [106,1,18,251,56]))) (Tree.node (Tree.node (Tree.leaf [100,123,14,22,3,345,568,631,63]) (Tree.leaf [])) (Tree.node (Tree.leaf [100,126,142,2,319,43,46,53,618,98,984]) (Tree.leaf [11,123,151,31,329,3,39,658])))) (Tree.node (Tree.node (Tree.node (Tree.leaf [109,126,231,461,63]) (Tree.leaf [11,15,24,319,391,4,632,6])) (Tree.node (Tree.leaf [1,323,330,392,4,459,46,631,81]) (Tree.leaf [102,39]))) (Tree.node (Tree.node (Tree.leaf [10,109,126,220,316,330,398,534]) (Tree.leaf [])) (Tree.node (Tree.leaf [100,2,285,81]) (Tree.leaf [32])))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf [145,220,399,5,661]) (Tree.leaf [152,212,21,32,458,618,813])) (Tree.node (Tree.leaf []) (Tree.leaf []))) (Tree.node (Tree.node (Tree.leaf [102,109,14,25,3,39,534,81,8]) (Tree.leaf [145,285,800])) (Tree.node (Tree.leaf [12,159,50]) (Tree.leaf [10,15,315,366,380,3,391,533,660,811])))) (Tree.node (Tree.node (Tree.node (Tree.leaf [145,23,38]) (Tree.leaf [14,1,221,285,4])) (Tree.node (Tree.leaf [10,32,4,5,62,632,6,681,810]) (Tree.leaf [15,230,2,318,39,45,61]))) (Tree.node (Tree.node (Tree.leaf [10,113,15,156,158,219,251,289,49,618]) (Tree.leaf [])) (Tree.node (Tree.leaf [141,226,2,533]) (Tree.leaf []))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf [200,20,246,461,504]) (Tree.leaf [14,1,158,28,32])) (Tree.node (Tree.leaf [215,2,33,398,534]) (Tree.leaf [13,39,46,61,811]))) (Tree.node (Tree.node (Tree.leaf []) (Tree.leaf [1,248,351,36,4,56,631])) (Tree.node (Tree.leaf [103,123,141,231,319,46]) (Tree.leaf [329,380,391])))) (Tree.node (Tree.node (Tree.node (Tree.leaf [188,219,398,461,46,63,8]) (Tree.leaf [112,285,31,319,350])) (Tree.node (Tree.leaf []) (Tree.leaf [102,316,463,468,501]))) (Tree.node (Tree.node (Tree.leaf [14,220,534,566,6]) (Tree.leaf [])) (Tree.node (Tree.leaf [158,200,226,34,632,984]) (Tree.leaf []))))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf [145,502]) (Tree.leaf [112,126,1,251,398,618,632,984])) (Tree.node (Tree.leaf [100,21,2,23,251,618,8]) (Tree.leaf []))) (Tree.node (Tree.node (Tree.leaf [102,116,126,138,23,25,3,461,63]) (Tree.leaf [12,15,212,221,22,232,284,350,631])) (Tree.node (Tree.leaf [12,231,390]) (Tree.leaf [24,251,366,3,39,533,811])))) (Tree.node (Tree.node (Tree.node (Tree.leaf []) (Tree.leaf [1,284,285,4,6])) (Tree.node (Tree.leaf [181,220,248,3,390,459,464,53]) (Tree.leaf [145,230,318,61,9]))) (Tree.node (Tree.node (Tree.leaf [100,126,214,2,251,289,316,330,345,50,6,681]) (Tree.leaf [])) (Tree.node (Tree.leaf [141,1,215,2,28,330,468,605]) (Tree.leaf []))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf [100,10,200,20,381,504,5]) (Tree.leaf [14,158,28,285])) (Tree.node (Tree.leaf [10,142,251,319,32,3]) (Tree.leaf [106,3,39]))) (Tree.node (Tree.node (Tree.leaf []) (Tree.leaf [101,10,221,251,4,56,5,660])) (Tree.node (Tree.leaf [103,123,231,319,46,605,618]) (Tree.leaf [15,31,366,811])))) (Tree.node (Tree.node (Tree.node (Tree.leaf [101,152,214,345,398,46,461]) (Tree.leaf [12,15,230,31,4,568,800])) (Tree.node (Tree.leaf [251,323,43,632,810]) (Tree.leaf []))) (Tree.node (Tree.node (Tree.leaf [1,14,25,3,398,533,6]) (Tree.leaf [])) (Tree.node (Tree.leaf [13,14,158,2,632,660]) (Tree.leaf [])))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf [100,10,1,116,145,200,502]) (Tree.leaf [145,3,390,398,60,632])) (Tree.node (Tree.leaf [318,810]) (Tree.leaf []))) (Tree.node (Tree.node (Tree.leaf [109,14,159,2,39,46,464,631]) (Tree.leaf [251,285,433,631,82])) (Tree.node (Tree.leaf [21,215,459,46,534,618,669,984]) (Tree.leaf [10,123,3,463,4])))) (Tree.node (Tree.node (Tree.node (Tree.leaf [102,1,109,215,23,252,35,38,461,464]) (Tree.leaf [11,141,463,468])) (Tree.node (Tree.leaf [119,126,1,142,323,459,53,5,681]) (Tree.leaf [15,316,39,45,46,658]))) (Tree.node (Tree.node (Tree.leaf [10,113,126,158,2,49,984]) (Tree.leaf [])) (Tree.node (Tree.leaf []) (Tree.leaf [219,251,316,322,3,436,628,630]))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf [200,214,35,6,661]) (Tree.leaf [])) (Tree.node (Tree.leaf [100,126,2,248,351,392,534,6]) (Tree.leaf [145,31,380,39,433,61]))) (Tree.node (Tree.node (Tree.leaf [289,3,434,468,492,618,6]) (Tree.leaf [168,248,31,350,351,43,56])) (Tree.node (Tree.leaf [1,215,319,98,984]) (Tree.leaf [628,811])))) (Tree.node (Tree.node (Tree.node (Tree.leaf [123,219,23,25,39,461]) (Tree.leaf [102,12,145,158,285,433,4,468,568])) (Tree.node (Tree.leaf []) (Tree.leaf [245,31,350,46,501]))) (Tree.node (Tree.node (Tree.leaf [11,15,251,3,534,566,63]) (Tree.leaf [])) (Tree.node (Tree.leaf [126,14,158,226,28,3,458,632,984]) (Tree.leaf [])))))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf [100,10,1,158,22,330,502,8]) (Tree.leaf [112,126,1,21,2,3,398,461,618,632])) (Tree.node (Tree.leaf [10,11,1,316,398,618,63]) (Tree.leaf []))) (Tree.node (Tree.node (Tree.leaf [102,103,109,23,3,35,398,464,492,63,68,812]) (Tree.leaf [102,158,221,22,232,251,468,800])) (Tree.node (Tree.leaf [103,12,231,319,46,53,624]) (Tree.leaf [123,251,39,46,533,62])))) (Tree.node (Tree.node (Tree.node (Tree.leaf []) (Tree.leaf [141,14,1,158,313,4,458,468])) (Tree.node (Tree.leaf [142,220,2,252,323,351,390,459,464,53,6,810]) (Tree.leaf [123,24,318,380,811]))) (Tree.node (Tree.node (Tree.leaf [156,213,219,251,25,316,345,468,534]) (Tree.leaf [])) (Tree.node (Tree.leaf [1,215,226,28,330,3,98]) (Tree.leaf [100,245,316,31,628,630,811]))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf [18,33,39]) (Tree.leaf [145,158,180,21,285,391,810])) (Tree.node (Tree.leaf [319,399,618]) (Tree.leaf [1,18,380,433,56,811]))) (Tree.node (Tree.node (Tree.leaf [100,10,123,126,22,25,39,464,534,63]) (Tree.leaf [])) (Tree.node (Tree.leaf [123,141,1,142,2,46,53,98,984]) (Tree.leaf [11,230,31,329,391,39,45])))) (Tree.node (Tree.node (Tree.node (Tree.leaf [1,156,215,231,492,66,8]) (Tree.leaf [11,15,230,321,325,4,800])) (Tree.node (Tree.leaf [180,200,231,251,31,323,392,398,43,63]) (Tree.leaf []))) (Tree.node (Tree.node (Tree.leaf [100,109,14,251,316,3,6,63]) (Tree.leaf [])) (Tree.node (Tree.leaf [158,2]) (Tree.leaf [158,16,21,251,32,398,3,436,630,660,9,99,999])))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf [100,10,1,116,22,33,399,661]) (Tree.leaf [145,810])) (Tree.node (Tree.leaf []) (Tree.leaf []))) (Tree.node (Tree.node (Tree.leaf [109,159,2,25,398,46,631]) (Tree.leaf [285,350,398,5])) (Tree.node (Tree.leaf [159,21,534,984]) (Tree.leaf [10,123,144,230,28,315,366,3,533,566,660])))) (Tree.node (Tree.node (Tree.node (Tree.leaf [220,23,333,38,399,492]) (Tree.leaf [141,14,24,285,31,391])) (Tree.node (Tree.leaf [10,12,323,5,681]) (Tree.leaf [15,158,230,2,380,468]))) (Tree.node (Tree.node (Tree.leaf [10,158,214,33,49,50]) (Tree.leaf [])) (Tree.node (Tree.leaf []) (Tree.leaf [169,219,251,3,628]))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf [116,18,39,6,81]) (Tree.leaf [14,1,212,24,28,32])) (Tree.node (Tree.leaf [2,248,534,6,681]) (Tree.leaf [15,380,39,61,811]))) (Tree.node (Tree.node (Tree.leaf [102,126,24,3,391,398,464,50,534,6,63,81]) (Tree.leaf [1,251,351,36,43,4,6])) (Tree.node (Tree.leaf [141,215,231,26,319,330,53,534,62]) (Tree.leaf [31,391,3,436])))) (Tree.node (Tree.node (Tree.node (Tree.leaf [159,219,23,25,39,461,8]) (Tree.leaf [102,24,285])) (Tree.node (Tree.leaf []) (Tree.leaf [251,39,46,468,501,65,658]))) (Tree.node (Tree.node (Tree.leaf [126,14,220,316,3,534,566]) (Tree.leaf [])) (Tree.node (Tree.leaf [14,158,200,215,251,398]) (Tree.leaf []))))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf [145,399,502]) (Tree.leaf [126,14,152])) (Tree.node (Tree.leaf []) (Tree.leaf []))) (Tree.node (Tree.node (Tree.leaf [116,14,2,23,25]) (Tree.leaf [350,433])) (Tree.node (Tree.leaf [103,390,459,534]) (Tree.leaf [10,15,366,391])))) (Tree.node (Tree.node (Tree.node (Tree.leaf []) (Tree.leaf [158,1,221,24,284,633])) (Tree.node (Tree.leaf [215,248,323,32,464,5]) (Tree.leaf [123,2,61]))) (Tree.node (Tree.node (Tree.leaf [126,15,158,213,214,219,251,289,984]) (Tree.leaf [])) (Tree.node (Tree.leaf [141,1,2,28,330,605]) (Tree.leaf []))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf [100,10,20,33,504,661]) (Tree.leaf [158,28])) (Tree.node (Tree.leaf [119,142,3,398,399,810]) (Tree.leaf [123,221,380,39,46,631,811]))) (Tree.node (Tree.node (Tree.leaf []) (Tree.leaf [1,168,221,31,4,56,5])) (Tree.node (Tree.leaf [126,141,319,53]) (Tree.leaf [101,123,31,329,436,45])))) (Tree.node (Tree.node (Tree.node (Tree.leaf [10,1,23,46,461]) (Tree.leaf [12,145,221,230,31,568,631,632])) (Tree.node (Tree.leaf [231,31,43,5,681]) (Tree.leaf []))) (Tree.node (Tree.node (Tree.leaf [1,316,398,566]) (Tree.leaf [])) (Tree.node (Tree.leaf [158,251,458,632,984]) (Tree.leaf [])))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf [10,1,11,116,124,18,200,2,22,33,469,504,661,81]) (Tree.leaf [145,21,60,632,813])) (Tree.node (Tree.leaf [10,20,248,319,392,533,6,631]) (Tree.leaf []))) (Tree.node (Tree.node (Tree.leaf [10,102,109,14,22,25,345,464,568,631]) (Tree.leaf [])) (Tree.node (Tree.leaf [1,200,21,215,435,459,46,53,534,618]) (Tree.leaf [366,463,501])))) (Tree.node (Tree.node (Tree.node (Tree.leaf [102,109,38,461,63]) (Tree.leaf [10,141,15,24,325,468,6])) (Tree.node (Tree.leaf [142,323,459,53]) (Tree.leaf [102,15,316,46,56,658]))) (Tree.node (Tree.node (Tree.leaf [126,39,398,534,984]) (Tree.leaf [])) (Tree.node (Tree.leaf []) (Tree.leaf [219,251,315,32,344,3,630]))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf [152,23,246,35,80]) (Tree.leaf [])) (Tree.node (Tree.leaf [100,10,126,142,215,248,252,319,351,6,810]) (Tree.leaf [106,24,39,566,56]))) (Tree.node (Tree.node (Tree.leaf [1,215,2,231,251,25,289,345,391,39,50,618,81,984]) (Tree.leaf [])) (Tree.node (Tree.leaf [215,330,53,98]) (Tree.leaf [145,316,468,630])))) (Tree.node (Tree.node (Tree.node (Tree.leaf [1,123,188,2,25,289,398,63]) (Tree.leaf [158,22,4,468,568,623,632])) (Tree.node (Tree.leaf [103,31,43,623,624]) (Tree.leaf [251,350,366]))) (Tree.node (Tree.node (Tree.leaf [251,316,3,464,63]) (Tree.leaf [])) (Tree.node (Tree.leaf [126,156,21,226,2,34,461,984]) (Tree.leaf [])))))))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf [100,10,1,146,158,159,188,200,20,2,22,252,399,631]) (Tree.leaf [112,156,200,21,226,2,3,398])) (Tree.node (Tree.leaf []) (Tree.leaf []))) (Tree.node (Tree.node (Tree.leaf [10,18,2,214,25,398,63,812]) (Tree.leaf [12,145,158,232,2,350,4,468,58,623])) (Tree.node (Tree.leaf [103,12,330,605,631]) (Tree.leaf [])))) (Tree.node (Tree.node (Tree.node (Tree.leaf [214,35,461,80]) (Tree.leaf [])) (Tree.node (Tree.leaf [100,11,215,3,351,392,53,618,632,681]) (Tree.leaf [106,24,61,814]))) (Tree.node (Tree.node (Tree.leaf [113,1,15,156,215,219,251,25,3,345,391,39,468,618,81]) (Tree.leaf [])) (Tree.node (Tree.leaf [1,215,330,3,984,98]) (Tree.leaf [145,219,245,251,31,366,380,630]))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf [100,10,1,124,22,39,399,504,81]) (Tree.leaf [141,180,21,28,391,60])) (Tree.node (Tree.leaf [10,392,534,6]) (Tree.leaf [106,1,18,251,31]))) (Tree.node (Tree.node (Tree.leaf [102,1,14,156,22,3,32,345,39,464,568,631,63]) (Tree.leaf [])) (Tree.node (Tree.leaf []) (Tree.leaf [123,144,151,31,329,39])))) (Tree.node (Tree.node (Tree.node (Tree.leaf []) (Tree.leaf [12,15,24,319,391,6])) (Tree.node (Tree.leaf [330,392,459,46,631,81]) (Tree.leaf [102,15,39,46,56]))) (Tree.node (Tree.node (Tree.leaf [109,126,220,316,33,398,534]) (Tree.leaf [])) (Tree.node (Tree.leaf [100,285]) (Tree.leaf [219,32,3])))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf []) (Tree.leaf [126,152,1,212,21,813])) (Tree.node (Tree.leaf []) (Tree.leaf []))) (Tree.node (Tree.node (Tree.leaf [109,14,25,461,534]) (Tree.leaf [])) (Tree.node (Tree.leaf [390]) (Tree.leaf [10,15,16,230,366,380,3,391,660])))) (Tree.node (Tree.node (Tree.node (Tree.leaf [220,38]) (Tree.leaf [14,158,1,221,284,285,433,4])) (Tree.node (Tree.leaf []) (Tree.leaf [15,2,380,39,45,61]))) (Tree.node (Tree.node (Tree.leaf [10,158,219,251,25,289,49,492,534,618]) (Tree.leaf [])) (Tree.node (Tree.leaf [141,226,2,28,285,533]) (Tree.leaf []))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf [100,18,200,20,246,39,461,504,66,661,80]) (Tree.leaf [1,158,313,32,984])) (Tree.node (Tree.leaf [101,142,248,398,533,534]) (Tree.leaf []))) (Tree.node (Tree.node (Tree.leaf []) (Tree.leaf [158,248,31,351,36,4,56,631])) (Tree.node (Tree.leaf [103,123,141,319,46,605]) (Tree.leaf [101,123,145,31,329,380,391,436,811])))) (Tree.node (Tree.node (Tree.node (Tree.leaf [100,152,159,188,219,332,38,398,46]) (Tree.leaf [112,158,285,31,350,468,56])) (Tree.node (Tree.leaf [330,4,459,631,681]) (Tree.leaf [102,1,316,463,468,501]))) (Tree.node (Tree.node (Tree.leaf [14,220,289,316,6]) (Tree.leaf [])) (Tree.node (Tree.leaf []) (Tree.leaf []))))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf [100,10,1,200,20,22,469,502,661,8]) (Tree.leaf [1,2,34,398,461,618,632,984])) (Tree.node (Tree.leaf [10,1,21,2,23,251]) (Tree.leaf []))) (Tree.node (Tree.node (Tree.leaf []) (Tree.leaf [102,212,22,350,468,800])) (Tree.node (Tree.leaf [103,12,231,390,459]) (Tree.leaf [10,123,16,251,3,39,533,811])))) (Tree.node (Tree.node (Tree.node (Tree.leaf []) (Tree.leaf [1,158,284,285,313,4,458,6])) (Tree.node (Tree.leaf [181,220,252,351,459,5,53]) (Tree.leaf [145,230,318,61,9]))) (Tree.node (Tree.node (Tree.leaf [100,126,213,214,2,251,25,316,345,391,50,681]) (Tree.leaf [])) (Tree.node (Tree.leaf []) (Tree.leaf [100,144,316,322,366,628,630]))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf [100,10,200,20,381,504,5]) (Tree.leaf [14,145,21,285])) (Tree.node (Tree.leaf []) (Tree.leaf [106,18,380,3,39,433,811]))) (Tree.node (Tree.node (Tree.leaf [25,3,35,464,534,63]) (Tree.leaf [101,10,221,251,4,5,660])) (Tree.node (Tree.leaf [103,142,319,46,53,605,618,62]) (Tree.leaf [])))) (Tree.node (Tree.node (Tree.node (Tree.leaf [101,152,345,398,46,461,63,66,8]) (Tree.leaf [])) (Tree.node (Tree.leaf [251,323,43,632,810]) (Tree.leaf []))) (Tree.node (Tree.node (Tree.leaf [109,14,316,3,398,6,63]) (Tree.leaf [])) (Tree.node (Tree.leaf [158,458,632,660]) (Tree.leaf [])))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf [1,116,145,200,399,5,504]) (Tree.leaf [])) (Tree.node (Tree.leaf [810]) (Tree.leaf []))) (Tree.node (Tree.node (Tree.leaf [109,159,2,25,39,464]) (Tree.leaf [145,251,285,82])) (Tree.node (Tree.leaf [46,534,669]) (Tree.leaf [10,144,21,28,315,3,4])))) (Tree.node (Tree.node (Tree.node (Tree.leaf [1,109,215,252,345,35,461]) (Tree.leaf [102,11,141,285,391,463,468])) (Tree.node (Tree.leaf [119,12,142,323,459,53,631,681]) (Tree.leaf []))) (Tree.node (Tree.node (Tree.leaf []) (Tree.leaf [])) (Tree.node (Tree.leaf []) (Tree.leaf [102,219,251,315,316,3]))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf []) (Tree.leaf [14,24,28,313,461,463])) (Tree.node (Tree.leaf [10,12,126,2,248,392,6]) (Tree.leaf [145,39,61,811]))) (Tree.node (Tree.node (Tree.leaf [102,126,289,464,534,6]) (Tree.leaf [])) (Tree.node (Tree.leaf [141,215,319,53,98,984]) (Tree.leaf [811])))) (Tree.node (Tree.node (Tree.node (Tree.leaf [219,23,25,398,4,461,8]) (Tree.leaf [102,12,24,285,350,433,4,468,568])) (Tree.node (Tree.leaf []) (Tree.leaf [251,316,350,46,501,65]))) (Tree.node (Tree.node (Tree.leaf [11,316,534,566,618,63]) (Tree.leaf [])) (Tree.node (Tree.leaf [126,14,158,226,251,3,533,632,984]) (Tree.leaf [])))))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf [100,10,1,158,159,20,2,22,252,8]) (Tree.leaf [])) (Tree.node (Tree.leaf [1,316,464,618,63]) (Tree.leaf []))) (Tree.node (Tree.node (Tree.leaf [102,103,109,116,123,138,18,214,35,398,464,492,63,68,812]) (Tree.leaf [102,145,158,22,232,251,284,468,800])) (Tree.node (Tree.leaf [103,12,319,53,624]) (Tree.leaf [123,230,350,366,391,39,501,62])))) (Tree.node (Tree.node (Tree.node (Tree.leaf [106,145,188,214,220,285,35,39]) (Tree.leaf [14,1,158,285,313,458,468])) (Tree.node (Tree.leaf [100,142,220,248,252,318,323,351,392,464,53,632,6,810]) (Tree.leaf []))) (Tree.node (Tree.node (Tree.leaf []) (Tree.leaf [])) (Tree.node (Tree.leaf [1,215,285,3,98]) (Tree.leaf [101,245,316,630]))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf []) (Tree.leaf [14,158,180,21,28,285,390,391,632,810])) (Tree.node (Tree.leaf [398,399,534]) (Tree.leaf [1,18,251,433,811]))) (Tree.node (Tree.node (Tree.leaf [100,123,22,25,391,534,631,63]) (Tree.leaf [])) (Tree.node (Tree.leaf [123,126,141,1,142,21,2,319,53,618,98,984]) (Tree.leaf [11,329,391,39,436,45,811])))) (Tree.node (Tree.node (Tree.node (Tree.leaf [215,231,63,66,8]) (Tree.leaf [11,12,319,391,4])) (Tree.node (Tree.leaf []) (Tree.leaf [102,15,16,24,566]))) (Tree.node (Tree.node (Tree.leaf [14,158,220,251,316,3,6]) (Tree.leaf [])) (Tree.node (Tree.leaf [200,2]) (Tree.leaf [])))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf [100,10,1,200,220,33,399,5]) (Tree.leaf [152,21,458,810])) (Tree.node (Tree.leaf []) (Tree.leaf []))) (Tree.node (Tree.node (Tree.leaf [102,109,25,345,398,631,8]) (Tree.leaf [285,398,826])) (Tree.node (Tree.leaf [159,21,50,984]) (Tree.leaf [])))) (Tree.node (Tree.node (Tree.node (Tree.leaf [145,156,23,333,35,38,399]) (Tree.leaf [])) (Tree.node (Tree.leaf [10,323,4,459,5,6,681]) (Tree.leaf [230,2,39,45,468,61]))) (Tree.node (Tree.node (Tree.leaf [10,15,156,251,289,330,33,49,81]) (Tree.leaf [])) (Tree.node (Tree.leaf [141,251,285,533,811]) (Tree.leaf [102,169,251,322,3]))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf [116,220,246,39,461,6,81]) (Tree.leaf [14,1,158,212,28,32,461])) (Tree.node (Tree.leaf [2,246,33,398,6]) (Tree.leaf [15,380,61,811]))) (Tree.node (Tree.node (Tree.leaf [109,126,156,22,289,391,464,492,534,6,63,81]) (Tree.leaf [251,31,351,36,43,6])) (Tree.node (Tree.leaf []) (Tree.leaf [101,31,380,391])))) (Tree.node (Tree.node (Tree.node (Tree.leaf []) (Tree.leaf [102,14,24,285,631])) (Tree.node (Tree.leaf []) (Tree.leaf [15,251,31,46,501,65]))) (Tree.node (Tree.node (Tree.leaf [109,126,14,220,316,534,566]) (Tree.leaf [])) (Tree.node (Tree.leaf [14,158,200,398,618]) (Tree.leaf []))))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf [100,10,1,116,145,200,2,252,502]) (Tree.leaf [126,1,34,458])) (Tree.node (Tree.leaf [145,318,618,631]) (Tree.leaf []))) (Tree.node (Tree.node (Tree.leaf [116,2,23,332]) (Tree.leaf [12,325,631])) (Tree.node (Tree.leaf []) (Tree.leaf [10,15,366,380,39])))) (Tree.node (Tree.node (Tree.node (Tree.leaf []) (Tree.leaf [158,1,221,24,433,633,6])) (Tree.node (Tree.leaf [220,248,32,399,464,5,6]) (Tree.leaf [158,2,318,46,9]))) (Tree.node (Tree.node (Tree.leaf [100,156,213,214,219,289,345,984]) (Tree.leaf [])) (Tree.node (Tree.leaf [141,142,2,285,330,605]) (Tree.leaf []))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf [220,33,461,661]) (Tree.leaf [])) (Tree.node (Tree.leaf [142,180,399,810]) (Tree.leaf [106,13,1,18,380,39,631,6]))) (Tree.node (Tree.node (Tree.leaf []) (Tree.leaf [158,221,31,4])) (Tree.node (Tree.leaf [123,126,141,142,319,53,605]) (Tree.leaf [15,31,329,391,436,45,66])))) (Tree.node (Tree.node (Tree.node (Tree.leaf [101,1,23,246,398,46,63]) (Tree.leaf [12,141,145,15,230,31,325,568,632])) (Tree.node (Tree.leaf [231,43,624]) (Tree.leaf []))) (Tree.node (Tree.node (Tree.leaf []) (Tree.leaf [])) (Tree.node (Tree.leaf [14,158,251,458,81]) (Tree.leaf [])))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf [100,10,1,116,124,18,2,469,504,661,81]) (Tree.leaf [145,21,28,34,390,43,60,632,813])) (Tree.node (Tree.leaf [10,20,248,318,319,392,631]) (Tree.leaf []))) (Tree.node (Tree.node (Tree.leaf []) (Tree.leaf [101,285,3,5,631])) (Tree.node (Tree.leaf [21,46,534,984]) (Tree.leaf [366,463,501])))) (Tree.node (Tree.node (Tree.node (Tree.leaf [102,215,23,38,461]) (Tree.leaf [11,141,15,221,24,325,468,6])) (Tree.node (Tree.leaf [1,142,459,464]) (Tree.leaf [102,15,2,316,46,56,658]))) (Tree.node (Tree.node (Tree.leaf [126,231,330,49,534,984]) (Tree.leaf [])) (Tree.node (Tree.leaf []) (Tree.leaf [102,315,344,3,630,9,99,999]))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf [188,220,23,246,80]) (Tree.leaf [])) (Tree.node (Tree.leaf []) (Tree.leaf [106,230,24,39,61]))) (Tree.node (Tree.node (Tree.leaf [215,251,25,289,3,391,39,434,50,618,984]) (Tree.leaf [])) (Tree.node (Tree.leaf [123,215,53,984,98]) (Tree.leaf [])))) (Tree.node (Tree.node (Tree.node (Tree.leaf [1,123,188,2,25,39,461]) (Tree.leaf [])) (Tree.node (Tree.leaf [12,1,248,31,623]) (Tree.leaf [102,251,316,350,366,391,501,65]))) (Tree.node (Tree.node (Tree.leaf [15,21,251,316,3,533,63]) (Tree.leaf [])) (Tree.node (Tree.leaf [21,226,34,3,458,984]) (Tree.leaf []))))))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf [100,10,1,146,159,200,20,2,22,252,502]) (Tree.leaf [112,226,2,34,3,398,618])) (Tree.node (Tree.leaf [10,1,251,316,618,63]) (Tree.leaf []))) (Tree.node (Tree.node (Tree.leaf [102,1,116,123,138,152,2,214,35,464,68,812]) (Tree.leaf [12,145,251,2,284,325,4])) (Tree.node (Tree.leaf []) (Tree.leaf [15,350,366,3,39,501,99,999])))) (Tree.node (Tree.node (Tree.node (Tree.leaf []) (Tree.leaf [])) (Tree.node (Tree.leaf [215,220,248,3,351,392,464,53,6]) (Tree.leaf [123,145,230,39]))) (Tree.node (Tree.node (Tree.leaf [113,156,219,251,25,3,345,391,39,50,534,618,81]) (Tree.leaf [])) (Tree.node (Tree.leaf [226,285,330,3,98]) (Tree.leaf [144,245,315,628,630]))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf [116,124,18,200,20,33,504,629,661,81]) (Tree.leaf [])) (Tree.node (Tree.leaf [101,142,181,319,631]) (Tree.leaf [106,1,241,433]))) (Tree.node (Tree.node (Tree.leaf [100,123,22,3,345,534,568,631,63]) (Tree.leaf [])) (Tree.node (Tree.leaf [21,319,46,53,618,98,984]) (Tree.leaf [123,31,39])))) (Tree.node (Tree.node (Tree.node (Tree.leaf [100,231,38,398,461,63,66]) (Tree.leaf [319,4,632])) (Tree.node (Tree.leaf [31,323,330,392,398,631]) (Tree.leaf []))) (Tree.node (Tree.node (Tree.leaf []) (Tree.leaf [])) (Tree.node (Tree.leaf [100,200,2,251,81]) (Tree.leaf [32,3])))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf [100,10,1,116,145,200,20,220,399,5]) (Tree.leaf [152,21,458,813])) (Tree.node (Tree.leaf []) (Tree.leaf []))) (Tree.node (Tree.node (Tree.leaf []) (Tree.leaf [145,251,285,350,398,5,800])) (Tree.node (Tree.leaf [100,12,159,390,50,586,984]) (Tree.leaf [10,15,315,366,380,3,566,660,811])))) (Tree.node (Tree.node (Tree.node (Tree.leaf [145,156,23,333,38,492]) (Tree.leaf [141,14,221,31,433])) (Tree.node (Tree.leaf [10,142,32,4,464,5,632,6,681,810]) (Tree.leaf [123,15,230,2,318,39,45,61]))) (Tree.node (Tree.node (Tree.leaf [15,156,158,219,251,289,316,33]) (Tree.leaf [])) (Tree.node (Tree.leaf []) (Tree.leaf []))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf [116,200,20,246,39,399,461]) (Tree.leaf [14,158,28])) (Tree.node (Tree.leaf []) (Tree.leaf [46,61,811]))) (Tree.node (Tree.node (Tree.leaf []) (Tree.leaf [1,351,36,56])) (Tree.node (Tree.leaf [103,123,126,231,46,62,984]) (Tree.leaf [])))) (Tree.node (Tree.node (Tree.node (Tree.leaf [100,152,23,332,39,398,46,63,8]) (Tree.leaf [])) (Tree.node (Tree.leaf []) (Tree.leaf [251,316,31,463,468,501]))) (Tree.node (Tree.node (Tree.leaf [14,534,566,6]) (Tree.leaf [])) (Tree.node (Tree.leaf [14,145,158,200,226,319,34,618,984]) (Tree.leaf []))))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf [100,10,1,145,200,399,661]) (Tree.leaf [126,158,251,2,34])) (Tree.node (Tree.leaf []) (Tree.leaf []))) (Tree.node (Tree.node (Tree.leaf [100,102,1,116,138,23,332,39,398,461]) (Tree.leaf [12,15,221,22,284,325,350,631])) (Tree.node (Tree.leaf [103,231,390]) (Tree.leaf [])))) (Tree.node (Tree.node (Tree.node (Tree.leaf []) (Tree.leaf [])) (Tree.node (Tree.leaf [181,248,459,464,5]) (Tree.leaf [318,433,61,9]))) (Tree.node (Tree.node (Tree.leaf [100,156,214,2,251,289,316,330,345,391,50,6]) (Tree.leaf [])) (Tree.node (Tree.leaf [141,1,215,2,28]) (Tree.leaf []))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf [116,33,381,504]) (Tree.leaf [14,145,158,28,285])) (Tree.node (Tree.leaf [10,142,20,251,3,399,62]) (Tree.leaf [106,18,3,39,6]))) (Tree.node (Tree.node (Tree.leaf []) (Tree.leaf [10,221,391,56,5,660])) (Tree.node (Tree.leaf []) (Tree.leaf [15,31,366,391,436,45])))) (Tree.node (Tree.node (Tree.node (Tree.leaf []) (Tree.leaf [12,15,221,230,31,568,631,800])) (Tree.node (Tree.leaf [231,43,62,624]) (Tree.leaf []))) (Tree.node (Tree.node (Tree.leaf [1,14,316,39,398,533,6,63]) (Tree.leaf [])) (Tree.node (Tree.leaf [13,14,158,251,285,632]) (Tree.leaf [])))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf []) (Tree.leaf [145,32,390,463])) (Tree.node (Tree.leaf [318,32,810]) (Tree.leaf []))) (Tree.node (Tree.node (Tree.leaf [109,159,2,345,39,46,464,631]) (Tree.leaf [])) (Tree.node (Tree.leaf [21,215,435,459,46,618,984]) (Tree.leaf [10,123,144,28,3,463,658])))) (Tree.node (Tree.node (Tree.node (Tree.leaf [102,1,215,220,23,345,38,461,464,66]) (Tree.leaf [11,141,468])) (Tree.node (Tree.leaf []) (Tree.leaf [102,15,24,316,46,658]))) (Tree.node (Tree.node (Tree.leaf [113,126,330,49]) (Tree.leaf [])) (Tree.node (Tree.leaf []) (Tree.leaf []))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf [214,220,35,66]) (Tree.leaf [])) (Tree.node (Tree.leaf [100,12,126,142,318,319,351,392,534,6,810]) (Tree.leaf []))) (Tree.node (Tree.node (Tree.leaf []) (Tree.leaf [145,168,1,248,31,350,351,43,56])) (Tree.node (Tree.leaf [123,215,53,98,984]) (Tree.leaf [630])))) (Tree.node (Tree.node (Tree.node (Tree.leaf [123,152,219,231,25,398,461]) (Tree.leaf [158,350,433,4,468,568,632])) (Tree.node (Tree.leaf []) (Tree.leaf [251,2,316,350,366,501,65]))) (Tree.node (Tree.node (Tree.leaf [11,533,534,566,63]) (Tree.leaf [])) (Tree.node (Tree.leaf []) (Tree.leaf [])))))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf []) (Tree.leaf [112,1,21,251,2,34,3,390,398,461,618])) (Tree.node (Tree.leaf [10,11,1,2,316,398,63]) (Tree.leaf []))) (Tree.node (Tree.node (Tree.leaf [102,109,18,188,23,25,3,332,398,461,464,63,68,8]) (Tree.leaf [])) (Tree.node (Tree.leaf [103,12,159,226,319,459,46,53]) (Tree.leaf [123,230,251,350,366,3,391,39,46,501,533,62])))) (Tree.node (Tree.node (Tree.node (Tree.leaf []) (Tree.leaf [141,14,158,285,458])) (Tree.node (Tree.leaf []) (Tree.leaf [123,380,811]))) (Tree.node (Tree.node (Tree.leaf [100,126,156,213,2,25,391,468,50,534,681]) (Tree.leaf [])) (Tree.node (Tree.leaf [1,215,28,319,468]) (Tree.leaf []))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf [100,10,18,33,39,5]) (Tree.leaf [180,285,391,810])) (Tree.node (Tree.leaf [142,21,319,399,618]) (Tree.leaf []))) (Tree.node (Tree.node (Tree.leaf []) (Tree.leaf [])) (Tree.node (Tree.leaf [123,1,142,586]) (Tree.leaf [391,45])))) (Tree.node (Tree.node (Tree.node (Tree.leaf [1,156,231,246,345,38,398,461,66,8]) (Tree.leaf [12,15,158,230,325,4,468,800])) (Tree.node (Tree.leaf [200,231,251,323,398,43,46,62,624,63,810]) (Tree.leaf []))) (Tree.node (Tree.node (Tree.leaf [100,109,1,14,25,316,39,398,63]) (Tree.leaf [])) (Tree.node (Tree.leaf []) (Tree.leaf [102,145,21,398,436,501,630,660,9,99,999])))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf [100,10,116,22,399,5,661]) (Tree.leaf [145,810])) (Tree.node (Tree.leaf []) (Tree.leaf []))) (Tree.node (Tree.node (Tree.leaf [159,2,25,35,46,464,534]) (Tree.leaf [325,350,5])) (Tree.node (Tree.leaf []) (Tree.leaf [144,21,230,28,366,3,4,533])))) (Tree.node (Tree.node (Tree.node (Tree.leaf []) (Tree.leaf [14,285,31,391])) (Tree.node (Tree.leaf [10,119,12,142,323,5,681]) (Tree.leaf [15,158,2,46]))) (Tree.node (Tree.node (Tree.leaf [10,158,2,3,534,984]) (Tree.leaf [])) (Tree.node (Tree.leaf []) (Tree.leaf [102,219,251,329,3,436,628]))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf [116,18,246,81]) (Tree.leaf [])) (Tree.node (Tree.leaf [100,2,246,248,351,534,6,681]) (Tree.leaf [145,15,380,39,811]))) (Tree.node (Tree.node (Tree.leaf [102,103,126,15,156,231,289,3,464,492,534,6,81]) (Tree.leaf [168,251,31,351,43])) (Tree.node (Tree.leaf [126,141,215,231,26,319,53,534,62,984]) (Tree.leaf [110,391,501,628,811])))) (Tree.node (Tree.node (Tree.node (Tree.leaf [219,231,23,25,39,398,4,461,68,8]) (Tree.leaf [102,12,145,24,285])) (Tree.node (Tree.leaf []) (Tree.leaf []))) (Tree.node (Tree.node (Tree.leaf []) (Tree.leaf [])) (Tree.node (Tree.leaf [215,2,251,984]) (Tree.leaf []))))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf [100,10,1,145,200,318,399]) (Tree.leaf [])) (Tree.node (Tree.leaf []) (Tree.leaf []))) (Tree.node (Tree.node (Tree.leaf [14,159,2,23,398,464,534]) (Tree.leaf [145,212,350])) (Tree.node (Tree.leaf [103,390,459]) (Tree.leaf [15,21,230,366,3,391,463])))) (Tree.node (Tree.node (Tree.node (Tree.leaf []) (Tree.leaf [158,1,221,284,285,31,350,433])) (Tree.node (Tree.leaf [215,323,32,4,459,464,5,6,810]) (Tree.leaf []))) (Tree.node (Tree.node (Tree.leaf []) (Tree.leaf [])) (Tree.node (Tree.leaf [226,2,28]) (Tree.leaf []))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf []) (Tree.leaf [14,158,180,28])) (Tree.node (Tree.leaf [101,119,142,248,3,398,399,534,810]) (Tree.leaf [106,13,380,39,56,631,811]))) (Tree.node (Tree.node (Tree.leaf []) (Tree.leaf [])) (Tree.node (Tree.leaf [126,141,215,46,53,605]) (Tree.leaf [101,123,145,31,329,391,436,45])))) (Tree.node (Tree.node (Tree.node (Tree.leaf [10,23,398,46,461,63]) (Tree.leaf [221,230,285,31,325,350,56,631])) (Tree.node (Tree.leaf []) (Tree.leaf []))) (Tree.node (Tree.node (Tree.leaf [1,398,566]) (Tree.leaf [])) (Tree.node (Tree.leaf [112,145,158,200,251,458,632,984]) (Tree.leaf [])))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf [100,10,1,11,116,124,22,39,469,504,661,81]) (Tree.leaf [21,32,43,60,632])) (Tree.node (Tree.leaf []) (Tree.leaf []))) (Tree.node (Tree.node (Tree.leaf [14,156,22,3,345,39,464,631]) (Tree.leaf [])) (Tree.node (Tree.leaf [1,142,215,46,53,618]) (Tree.leaf [])))) (Tree.node (Tree.node (Tree.node (Tree.leaf [102,109,11,38,461,63]) (Tree.leaf [])) (Tree.node (Tree.leaf [142,323,459,53,631]) (Tree.leaf [102,15,202,230,46,56,5]))) (Tree.node (Tree.node (Tree.leaf [126,316,398,534,984]) (Tree.leaf [])) (Tree.node (Tree.leaf []) (Tree.leaf [219,251,344,3,436,630]))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf [106,246,35,461,66,80]) (Tree.leaf [])) (Tree.node (Tree.leaf [100,11,126,142,21,215,319,351,6,810]) (Tree.leaf [106,24,31,566]))) (Tree.node (Tree.node (Tree.leaf [2,231,251,289,345,39,468,534,81,984]) (Tree.leaf [])) (Tree.node (Tree.leaf []) (Tree.leaf [145,251,380,630])))) (Tree.node (Tree.node (Tree.node (Tree.leaf []) (Tree.leaf [22,284,350,4,468,568,58,623])) (Tree.node (Tree.leaf [103,12,1,43,605,623]) (Tree.leaf [251,350,366,46,501,62]))) (Tree.node (Tree.node (Tree.leaf [21,251,464,63]) (Tree.leaf [])) (Tree.node (Tree.leaf [126,156,200,2,458,461,984]) (Tree.leaf []))))))))))

private def memList : ℕ → List ℕ → Bool
  | _, [] => false
  | x, hd :: tl => if Nat.beq x hd then true else memList x tl

private def preChunks : List ℕ :=
  [46813746637839555750939806383436096795005696346113,7436166024977440191020031653281197142729032116212155,95545703470977483547046984653890719800706985889951,20740043362233875948921761662950368843016417031753729,10756728825107150132025981492393917333032995915536685,7439751262895189992848445159221374237254732115614437,14077233593125352790005775787026322045927698463142047,4115658100325780153720748171247618883695575746744322,34672048288220274896872194535383756860077673573492738,11416659621240646786085088397897020166391689614725122,41296268618101142249358596288611730520385150698103028,24705594940254496548322566915000501289889841507469755,142314704110247578742615877422647653550552177244319,155611723215556186827945274447239260850757011073112,14082437816055339624700009990843614566371483952322561,153989581406706957204773111699196958044153929535874,93581787876611333439997517928871388220869989458732,4117604066907073920925504564665953929663890518767618,4772671750376180494398826724137562901403088569155587,60450942238016485877363207879220853079487979663363,11415037479355534890139582315614638642743359820098135,18052541037573497388742591928299965696263428803895540,93558978626108560699205442500499557176501177250178,11474509162571701818597088902046771217657468951728130,25446113699123315753376425653840428736390760838355659,8795386822052021901586408206572678809252523476518915,17444552073382549330333390407639194889592288943370485,46813746637839556048349091508180690653789231778165,144600843483687868713925255207773360404779550177581,93581799022374170070533174033787596826210529304892,14731982198534291761347952936459237261459889541411046,12118520393334005861801350717172583440913101261961219,31989423976368780353068143299950625403904285641021699,31992980532664159814128754982198086927614068724400812,14739129867833718203101519138651093707636091603917484,24038824625056497675581152948649606016666291190896885,142314703184452907902896660789405268835362421841923,93581790206867954831433211208969806634159988109671,34662008715739538380284967921280607056955591551356930,93604634990067226620819760594126505280251162008009,24054086496839590729639595008316563891642864584624130,149119820646059054704126604919531144878971619177118,49761493514870049765357602744324663997871313129858,35309956485589423194014575816554276219482572231723139,6781437722698507075688753844358427883768778896447789,4115634304956182268952966122647928371968191949502465,44638518133087072075530531242762624066240866142044248,31334625414735119188298674573255399362968256027561987,18710852857677941681275101199935163154051443199664798,48458739193720209789481929917935271571448544631184,93581799026983929964679439640716416818028803731558,34655203598742073986941946088755220768031921697460226,28121327270379981095715175676197834060429546022243116,93581812578388911522246637162612756751979564419673,7439751260025697788226732963517381815254907485775873,20110335834564335127359911197353612640607876135550978,4117598209405847895078773522126386578154954262841774,31334617978985365879637159972024684301397230799296643,3462526563998211538829174181769075121787209805787806,4115611481391855240497633158839287289089453141268739,102031106609153288285537447968434411116710808522840,24697162618800407252022498669811808748157468114164013,37984161789133654718425776195943952721854920802729985,7436192986578385215841505970878759138389151572824876,25585465289177132453845412369169569038387865254049951,149850738802973351761532712062489427708613248490019,93592575548887152361724840304249080718031223329186,46840742703574789384889464819934184189675041284908,93581799026981272806731458270508512748799536576513,21373073550426012200956130897344861635170288407679206,150450029439863882978047826043986711652442830800898,20110290985441199404874101599591479717717834738819516,25452945141916971927865814881324701998626214030729888,8094823697044343287415272697653162952180206165909505,93581801043232259150622122799575331341118385047725,8797968545882932777730126735883011590281592917987331,28027748805326053997494189375781535025030157519816949,140349851421574061015294637108361274287998488896087,34655149696679510473425293456834087053216183604279298,4117607385690113385950038895284398482195461342294018,140349853513289032812255531879504015278547971260504,14077229456723905202860080600345818582888983771280030,11510561280776586041327283992249194075559348190641082,9451441998242210922521574011217459744235708538165494,57209183260500348630044891562853193413073893216259,145899793669837532814299401482864797207385457766857,28121332325602917531676683295808278174306063980204690,12118842973993926949098792538102604704595320068380860,22043052798679191589197742041722622950208028803602691,14785924246262623316862225293372851440404695293540823,51406016443008985750732763036924995510588548964668,22027779672920491271130533657770364801975091949070482,4124407598620408005712548210048927932502987915573719,93581811418706605055846580045135400385911111991384,150128418312087892605400492399464738167309283102721,7436166036127812792051972516643955835410018161807434,28762427591390581419712582813715667628927957245452289,11458245505684305544858898012586098892992070350281319,45293588984334676872008776730054638454804809151621121,157226587540628795383668975504298646810495807716296,4817181608264071832110239629988321724159505064792066,150750194208177293937626567489802135531525287071745,7486542171550216416363899877648457375800905209192692,46822778441232834208979158421081733496869903927704,98788398609975271610749118348903738299416851052703,4117598209792371445517191836828309701661260009967618,48458738808408985902247196204240757764580687659009,21390242869371298121164842033735728933206019100848129,142314703647008299141583233383042559677127298271689,143303956338244906866160147226137932379933022097410,11510561280786600445247843515854878690466987760892647,141994843983729741818833676780908074214559553196278,46792349769722919322530810852911036911733129179694,11413415330742929723617347847101996428165579704578221,21373068478167520036092738153429538106081643562770676,7436190612404339910778402490348471491837878679374281,2807453971120007044284896697442595017828079985993887,93581800345200601150506086079949686643237941418416,8094823720270768731993795927588305617830631134203906,115652110620540338195107953889488181468007178963075,4772671750375911859220457966407449727679480402546690,4820422228110479956837271552923909107339457867231334,24693554522617661213943434151319780038610040943577089,93581801504468301296205032096493076020789084426768,17455241054720304004870056816259523568269654201735767,148868468870477733368748026807260110901713041889283,31989376744550697538866563308893747407933170090514433,4117599158810551907695267981732777982089297594245804,17455244533636969897380454322472484163465600854661122,18052491073527378806674732753712296179152529855850499,7441695027751983676384127792089263134875508468092930,46813746638068294655106246255772896600115258595487,93581800268334004825786902888004513360112072527874,8090897361328669336524894836872751448626130299449346,93581802277361100090893109157852640383086472030381,28769548271750889300909797540166676130974137445259266,18199371987550644132421359354651792581719664783006311,146224414777809567166100844701254272369991547478405,11428974214532726242562597274826321533085950354280522,160791530152712244683483516759422212829167770321140,93608918824861258058532530546052598472018333970434,21395105170617292134352387003503962902362075938691245,105593515608797289621075771841043869466992528507337,46818820057790853610646508000076988441244886636930,11416979481291393609246143993439944856891757258870785,45271543248162938234133125187116121268272771686179060,156959704608974407426717960889118921882005499085484,46813746639426653977906995975547665178268382622425,11416979481292228049040560920416405831925632166328322,8090918769653078644743296456718369898207414919340276,157553731955586227610259426478943365161149985841283,93581787878009681246816793330525541776683858835458,18061288004270121443464186882788761761244125962584066,107223269320002779311187318359687905430070956396547,48777639465383436724684500446625191869285115369474,25360667536311626480952498993797348225613255713931352,147891472838367458464675136749273593943523603837470,9498550347764534814664085811711190515855209846016234,14177642551340467806426671446084913923323487754541259,43281581735219143455800491175755384252003466542211375,23442240656258339066055149568872028154602992604867485,59151187905458919830563027957800047682943643002883,146221560282764105188311650628568277027458068312606,156955099510538807963533868131357974905156015467125,144942122321090885626648156139769998747155403381550,55290025731606890711568720533733261751318191661116,63415491793954012539871505994687398842142529048650,35317076398658673973570814965573773498439214219721615,16096069432641236676729543140370406243534657142598387,12165630985103379704093031832524079236030088030984451,103972174235877727388513875114242473464084012998916,7444935034801422951371266153891911230789923563900929,93611451195950906866934595636825660652862582847490,52688153186173496172959116751651954383000052959234,28779921652936091268771310156215824552799552831756547,28677630811262867772054119562456121541345548699703911,93581799026983931262088695349178693259391618316901,55588777664427625682484629332974778094617899309058,3460907430627627143452138812464901302635429869129730,6781437722698507075697649380609322870919164571162698,18065171222421420295227044897829237565604142270908561,93581810177356642216952326402254787859972714457474,14739140782340688033532285118574760551237493431732225,140349851423763392670684673021216151793283394820411,18071330740980591364730590477281857466135648598671448,103979770497157205980598494979800388386010978849154,3460908692083588677808140815335989170462956160786435,93560713672401379014767109450707028474824004470858,39287174562014418446998533176252205752117624404185090,52342748094809715631118199930913217228695916255916,28682821398443181498509535428352942993518641726071028,2806110040258766044043615385120878412661172170977893,18201659910748520916828544851853261052719303785187388,28668845792361976809044254957085939375216288876154883,31999783896194297911778808411592682998312130152383077,14780715102691984176530241312264555003811660627450540,14731960800973734880852828856207793809372165032642876,22038513514748249337948018591718144060926807960893755,93604634990067226620819638190383664658059645333975,39285193708246722362047353014195392084115631598733314,7458556201500865597812847552179997430710141609198408,39957157932659509959442533751760761629401582839798444,35982201569768897651969791357891010715090515565490862,143616989426454295558131933205733027041900943645441,8747636343778071787366478851085821341083394877196433,21375330350454969104773735334015429131297644370843835,11411476014188965432597348679736930708023877857972226,32660040095961611515710212646353006307822274063894772,39287174557919763249138402029513172859740564663685577,145878854196682245704189355127108205539245630167880,93581791204421350178200395465393036483554533941336,93589406060769296922628381884568361414727431098370,28762426776551521463973049064749409952467904700092419,29323597273712444174242443628982391096426143423866881,93581802740563676643788418489073549821217107843699,53964893149534572932337013209009873422217824442370,60821090005425326339142908106874627874903237333307,25348313280283149086074392173274738532752509707055477,18061285628081490415065458842662932242606064062143006,149443002583521985003127851793345077482080859855532,39304355591331020483167896011508829142548271879426049,43262459010989739460939888902616727336436590833453896,15435147163973100128723154024369349759746521677228035,148140718967520461500796036075790506636139261481162,149145992199255640675716237218925265278642642663767,22222727280326959819643953913475804814904300140646474,15394202304918974546027464966765672457464947973031939,11416979482528548455738494272054950049307894728890627,50720603039252354407480095801776479660237217863924,55609885319382991384797075136660955026307563190445,145878856206124059446329116464289512866607327352833,93604634990068020131621249001788677006605666459892,25360667533367161203788410841613041638677260812683352,145885503064702745893452785254811744053471007301634,9451761701028138950053990402013969569820235811758324,53990594759891939599921698990255278520830586671107,42626499316145902141512871530668310537483400600387585,142317236017494774310772677157311362161601651354213,6784680429455952329900248990386372911878676596103554,143962886772068110233242727530408956560705184893073,25360672601053804600243663026837129054036735465597045,4117598212728400389280752089694814015863117071839774,22038513668295792412829109615713232225059498195159043,15394206729834084268726674037648572189104894020336087,8090943502111120540613768034893439074578756331522051,11411450478512052884074740148877400556041561891145901,22038513668300406883632888897368422612711926625648884,46790910669314512612481886757673729830117345857539,22682551105613419434297229785301214396388929141911554,26751353624350389666533577942740392044083825968359909,36637274319064208073766204335981300709934358952417852,19371427814007622647219665857517010605341226892294927,15440996683347132268634782615147350441760758178664778,93585290797741594844670046043280936640839500320771,18110677106771823985585441090651842633497172821153794,18716359805319733158832706361992443908900881229945219,59145166702819049123494465936177892110231521990658,35966642837903724945463080805790807727209702220689950,6784680428672593021243016828244320099148704091998977,93581810177585269765130500799218851584899381758097,93581799021536754935996429852793179734727899222017,142314707355557472234467216126905956918215823069570,11411431145939385183369435126184750326775576798491464,93586080770479426732408531752855542266880167164148,144256707829599639829189446708208800426199712012290,115961042848610723741725427297614598694318043742209,93589563477547855010170500912001238161486653893221,22027780768204322836364434336255833837621523589951491,93582758427256411259421341234741864279798197434839,3463166282788684210485589850122344591016307883776002,18716362969929183231099940815951403102662746682951683,8094823700764425102439833324369369033621724679930256,18707266653391580482860031755971879174353888529967263,12072052074480926799250644276657176004685994765615107,4772671750375911953934988614480868986011859934167128,28668861812120797787981168245247523259320352769257574,22693586264042316510993529139943477378539006122266627,143937005270832044184111463654250520534991091214821,18052499981438159215513636733769209623072288543463597,4115634306666594952424288213219455094136787541953508,57529042850089700364975583566856155972724481595480,3460865608526929285865171914539609558478373903638772,140359198762035948836416463328068084158650586999413,93558954855003254424302131290313474345392600111106,26015740127802013471747192937203619477075379527619542,22869650469235181030010377148489196491412019938859564,5522605580320220518366466075236934970515740336064758,7439753022644802444794036381031287059456553786634358,52342748094166313058759179913113865851810634594463,12767701151942000586271786921051121888707300115265780,20775777201434677754626612222067391500296642976319761,152692360371032862252222078561133032128915727339523,4117599159202748103679785745876217382771691695696797,38075109989166261207030938778456961931895088322101336,46841514077902895161929199215159958497452288383790,3462525753431137999198530212437798500639023350136833,160135456239186891763077504637262430575345852488067,9451765650884107950695984114088209134610617089892440,8094823699978595258434941776065686291804641957400778,11416979481678186050411693194240804098515155040954541,51040462627672115700998014233718084741291696986810,4772671750299920025760660757052780717001924986308753,93589719659025302569431998504979134992025460414566,46824038434202746801159186475086093452254040299522,15450744129542274484911554358207429945936108407667230,10101923937580573957299050292849901283702953061536074,144256708753998179197468519711556331394696871330008,3470975057675435083572418141472235535970813078466562,36619430719200907004895488461694129386550940529799169,145878854196531230598540021512354006301878837492495,12165630986046616265008839037599483277126361439916602,93558951908086459044282628198894697004018384425220,18716364078075760801204586180204644822546895020259330,35407368213348455751591023568879342885464448817961360,4115634304956827904773372074136529762103905388333813,11413735190407803354652376830365281981295813793067777,8090941594932996532400909912140580641722532146190580,11434149425819302150913026901738143203694847371249837,9507371588421874051664177600420431452453614081515764,148528004406895000656540884076941008587805541247622,4163408110516984534862758492016979542313378977104232,39939962439216721093167351849855369922650562812364889,46814705571129908868923552387562677997603230063446,32658425714973611533621837061634936490906110696361986,93581814818350760953593882802134083593466414108674,36637265595225550798174227646943950596131617794691073,15394205938626727885870644847460144140058848173931279,4772670624035838651255546701767971333221860321675267,26766015237509625004760074096844963894744930261844070,47913881101814113119328511797687138213631745492377603,149759227150022227613890398693404578594372091649024,61087182498190116035298236525281170684003834548554,4117919016851667446642380603594629382562053001024115,147820859302877450017088796085265370404131273125990,11411430345583314846960816815133604251402317272336472,18716355365380515048728723860209230848234741639070621,36621394626968321074366533478670448643709379992650128,30226920446632325921506725726899566226764185182032629,2806154552622443204291602135756339684719021537251329,27419467114830067850044470155252986541302231691430148,113047539691404101098722199144898959913228325126145,21430231185501844697782417966460098687096666872147970,12072049208529598214667065247952011782535432717324289,15394205939938856266741546464281621462226548034113794,8141616191828450989274423842629383867718492811315529,55719762658741588113971632857839226719111305588910,55975442401961753312733156623806785375401585566156,33970184960928967897806878740606523285246714020371217,4772671750377162146085296133856071964264261844644566,59471839171351914579425720889138487867830729650179,21430226881459041804156564278393497162763664826130988,18707266640922990900131610899762818551298465335235018,22693586262344083912074503217241800006116254593876368,152069151655394322756822699454156059697722334062595,8094825615834110275005827608139422803786134672935185,33399928958973991662525493800110387795426730010189827,46790910669315635986868239031191868523400950455043,21421458684218460148937493382764356699799535663190018,36075783521802326822249855256463157823622714589771779,8094825615370868780926313479357201436208499231934465,93604634991314356768404981394989960035211184005293,46798695410386721295330544023746525418142369323010,11416982963994077816913046394604810793180774373438308,93581811108823904477408164417607691016757088182828,4131855759380919289129146435422960426929207457615873,142316443956178137445060074241267373707227420691073,50720603039252262199187276330334188071308610240983,4129915494581855200057217962048445610427004553095169,18754016319675901751009584705726415512807724873654274,59240981855250752658216220444303970315844165835153,36637271942874596611266111467932900966520419718418433,61087182496944000377145258587604886761057042832143,4117599312818799110318218973986377777784720296747009,144256711303277087228203694767786532495717820477542,26003111841916470355410805973736816355757320606935213,11416976770429121150570026423658328694894201587894274,6781437722698507076130706179752482307951832809286117,26008611827080111201628998290758950515819207140431873,147820859302877450017044849195918020453753733341740,4117598192124493578842766647008794627509931634331650,46798696422426781666638851801053071752410359052290,107854275954043528982593425586514146808396446670936,47239683574541671829899858228160245517793594817122306,93581799026981272806731445297588736481885392179201,93604634990067226620894533562757330175215299203074,22682551094469550432905829301104222338866436699588610,8094825615372155878679262787988677748341780702505445,9453041138995974731347799723585421209175204989069315,159221571633543498655714839950875745574194098735306,7491109365479644779196843550253360125550779167938634,4770364191611978913166417132299516770990006114633729,116931554543203914030330520228749810561515843170406,4115661737121364317568553805334121012514398212489218,144256707828430141172542244172593334583769294327896,11432847764773217736497572044886488425358402980416003,102674954436674702552769804869245717738648690667764,151797373573457590780560058535575519886690351755267,18716366610444169123522403302776201312689569751108130,61097463140479213995586000097805630165281417465859,29978350163341899752922045284872789906234272175362050,40614500777708722820450890209655763805601366166211201,48783025093838141479638333130909255265477615164260,43915246894075823139072448603636273021291010389387749,93581811108823904477381798104234160959852921052075,33298905968165207979439575048121308478021045963458563,141997063991561798491227242764994861319834179502792,93581810177357047377811675346527412716793982388369,22027798377577246597195874759060784479412000487288833,44591722804474209238949809169152945430285393915285592,160135456391632379493018624616326858113257171700665,29323614534494669697369182003806451330654891052399063,5474534763840904951621730901902431012155248816951540,6783058284711455362122428919233248142032923229427829,93558963063903811111469730304521820460009426028689,116601409217708697890120151379374040769382850760706,102670527352004197109368858387073121286025453740034,15394205939937984608816241135827286649041744430108673,18707289490667433567774984179455448225355610011822253,36637271783671412316548162053870645827727912056392080,93581799026983931514984865732843597651901098435428,161756648948719822605789098823971109384595939586051,14832712278411118685163782368508045032072183794022743,24100230521442402438541125021645842804625053483395389,11411478702741531663420717191012833468620225121680031,15440995410413218070417525648057423665915123208292837,26015733941893669649302928409594779962825944370139210,8094825615834110643442136938909779919915487626007084,46813746638483529377032547985771665292613820356781,107855234886084408434109390998587858447840631152641,12767704185223932829310897291254554360499731209130384,49464011799712760579533412041391210662373682991306,93588447895570957769211577576532507765912585875457,18757945195897144147677735662330085132567252666685442,11413735190407803223593366110018877001714640827484561,36637265617519335937344370829847136808844243481863012,93581799026982489696164970603068606750611824885761,26657864729845768375360451311138596750064358184280066,40614491132636654207304801906912550570594866454075962,15394205938153548879253602147860029925767547239211009,9447169432307491499155726524679789609504213695467920,30648039181337237488541483666608765835781455797703185,55905158336633634231363691119608540448309104349187,44570000588615888742765677001913842319717093883658640,160135455929075452280674762262946642369652094520249,52340049705055614528579848571933789301979733500772,12072052073081536832971728952585045401847004865236994,153327014958517861628344585886772829959976200761602,29978350164126293330784333871963597599941897182749242,22693586263193617652675228145983749979922768154591873,158513306624453568125735853830119006781171816208869,93584497417151014496385814622656875855240539498497,99430661466170408793524323715012331453587457576962,33298884083852170762595948607571961949261649175791619,8094825615834109832145752433919055673631485670199540,10106834294914227078868719865700322746663767243757656,58256962638378043797199863308871812803878936152337,64648633805893230424934276907316210716009223311562,15394205939938856266949639183884654128322135580246018,19362046817758439066217048527370521838127178314768940,2808754985444516739947065063326418993936035555725726,141994843982556808178086179140225021954070120040609,28074539708095178695650070061692536429048577435232673,4770410990805262600849408658237909346871129761913432,12773915567564608609796787155857957917306635092643942,18754062783666330400173693301565040285172730452515089,37941593489271752151427334825420491892374141786917265,21419842406039625030184063931594535258604230416095235,5474535243078559828430276683310720288175864099758168,19362046817758439820766599627509501384941094073010650,57226960815830795179851573979522287131573118194078,12773915567182583167130096382306064130308272074875450,29987456007957316356306323948771717478778987563340490,6784680429069659878210483414277617314432011896621057,40594715161597321553373222288529472251656526136084625,65999617520203810855707045102088791643701711734872,43915246892756777029384035716919733749661272176096270,29992959474209990232299623753500176517434742724192258,12072052073081686039950704611024628183806371306670083,40607367255222024505512504606446037672906808478929140,10106834293743693234031019103175552832053762747736067,44570025474315370157129149020064117753443972949655768,106232911424756962284173698441853551314045142830009,16045394522527472317783654132757564949646992702911105,4117279453703895518529097393063484104539064863037783,10756723124483244437238903961745341778903288563023960,10761906888103152095213040265184593217525045065160934,22693586261407400647470356410404452367961081407080451,47890535784146827059043086970984439419013460375464109,26003066166972570221852046568866330146072332966297603,4770387038485873269513906960717878711019012447044452,19362046817758439379295812269579451640475100477659238,48146963701199931570362403165415285630212161673304,5427744343564993576397254378206278215534223567274072,8749896134051791111804060627755176559653150238185957,113367403994741262825392099735950222228961169365179,11419241344201232472067300791598802555433290228043779,19371432398586277038295104335060071198238567570752072,51725876031960697984234576951592943653719871647747,2815248326255663086522329233643314267129987662792705,10101970234777522665099462850497331954489202414168181,99110009738323032863330940259484466196965383735512,11411450489667868729097396236648542599909523709526572,4115634304956184244289162258852967159110724793403393,147820859304499918565912483916576848649104029065218,93564050727802056017792095439182426470871382102018,106244319576216275537472950474542341806880274255960,93607490879930110651872455489892875068054410631170,140350967003550513711017609299446783582562301249538,33953628910065474880560528150208971580557585777954818,37292338036104390924569025155084791642068275682493142,12072052074404251611541866503601319764642877650037292,93581815357585233932630400135402971621019025936798,93582757956073923473833887780857973538468871014403,33298898999185098951983556702379018102872088269295618,93558965230822034189286344111367274212330233718787,23348658857232490316225330290921828469547020352229932,16049278533127744211556838117704878043714953513277542,93581802120980822149084426087392152705809099962371,46819923944714366787381139220724037384312134309890,22682551109479024466137328045784639743193141901000706,44570033066248446735210797541956879656224502668274149,21431855525165955330638364135995990545893672402033593,93581810177356530528258403727394210531913951905937,109804989033348547076908716221933078081782090801153,15394205147875652515247889475645513796622195466702850,48459051556106805594669081622474528596431379630083,22691639818920570986243626471290173989242754195206246,93604634990710572970779537472866046324890600942053,93558951909971022523350864339828007034724705897004,11424421311115823425777215783404085121360372166561794,16049278533127517798640756895963861483899453087685178,19373368873107625676779127809277811023279775864242519,20016753096581439973527054634969246909216961879232513,95550131481668922962393010058446814885922908027124,33970184981676738923103638142269869406435824476624898,24190895048163636745755845192882592963305770659908170,5520663575664630962997396677109220655831755554154813,4117598187104876729141384146388667061328217624283614,6784679641266074148491520366103794296502801687298136,18720237471048298816877487523734502252529804566861969,28074539708095179028084325925051203903426412862886458,2806106013416365279640972382837174342076925813637123,8090902593718827984601947752852455699645377608026172,4772671749833803315432893441584821124083834635511981,146196973013866838016900387098780399642037601704038,93581799026982304982992952202531255953186166411265,16045394522914674087335755896776366369010388997245569,46819132268900396660601310198622130929084624017978,30635083905518694709752545031848441428914507261470722,13428666081858903948217152276311222939328785846608527,41904205902951529342557503210612419990410112317061407,16091522855195514134029302242415240586807083353768832,142001348522762024984239147076222804836881011491160,66315652607045259293802852302090680743823695594072,4117919016301965799959994812347202217142493597608421,160455316053935819491537127882883285249103814144102,93558974214273236675272504602872009587698838508402,4132175615103697096476381230027420695321507484667906,23348658699814504652442284906380521218746912323147963,70483356179015700711392605095975249844380226296307,95545691852144675207279172029720580620758221353998,93610023249734803331320908422387830815910390665218,4770365005894334755292996613169570879309707565074434,4115634304961628762158629539950113702091360872376422,50720603039478433556973244951900523425310256928770,37288775633135379902890330551239691506792660448227586,149762864409638591168662494118988093509782065909762,28060904417815827324124597040875346998595876397224818,8141616515347750965976192531873052509268297285372504,24186322123243506974443596351106175111023710347204782,44569999637432075034505750472450593529472071234496513,46843708690807968575409536342628877329699359197329,22690025590629747946352591938449370203061973000654850,93604634992180699134144295979931614813965678780901,26670806376124602256692592049413632869543399038912514,30648037284849118947242701694742783510113111428420154,51063309741130670079106445445436726958428821682179,9542716082078273621895834755676817461345912101281924,3462530546626065732491730111780415325528286537752852,7439753022645222535286297694287522481388589116706819,8094827357144275267585853797103216739641896946637215,99427818121157614312192290260694170613442920235181,10106831897584304551915413682534212324465215870601219,151704866815315104118980035809205685857382673334488,23348653326647681098867561168656466630063370132818392,145558994531473369929118206625752458610970796378113,16751140597884777237582619988876596501047366488895718,31534780444076582158971565952919800232130987443302758,57843516807940528821252071021487632822500142997507,19371432396338262745244824666148622839860635407224834,156890213781970222023299261239113180916164586666639,93558963063903405994999934416764959918024240402690,10106834294914264297151840960249657681148962597798160,37928913365390998488883802761090063795952188569979096,4772671750376180494334841631043270650428316857872486,8096764777595858050253418243610077216900651482617858,117249673050994495847231257532286132150648845985793,93604634991351260864747866923605642288814715047938,33970193042845965929683348140483229667338867533940824,149762862165401409489543997579344190780532919898114,65016865098966416036715236347581465767784048638366,7436143200791155052975528228451238429232718245329567,46813746638557450674262552258239521754222604763352,93581799026981274419970338811306243742345832960002,27312615724838324750406682961743737830405261717787194,33961438809128606295846446530066136589224583922453064,26670806386181041371440788621960344132578556459879128,93582914608961620337341991165045014905244031652410,46841177942788796380161886004466369042404146679811,34718847438537133198506067311301465573706322710544385,23348653305670599711791266591622739490524011769923729,93581799029324514839979519434900015497212221286899,140349855440533989600354461152910018788485373106916,19362006072984191635911924939044988012138458245501186,22173013064941246248799154939810073243641762047099294,37947410469227970515734959871796472275547262039539713,27320062145293029637168140014927470028971402721204808,19371427815781439654404177683228875858865343085822536,60472674312816119494538495394388698413128717701121,4117599157187293011923597863211976603154517476950017,151407856583910181670688727746290779943557497100376,41249467906265208278891919485497450675201548394784769,156892113752077652934127981489420451648124743585794,12066203200891368039427332518069197669583244454934530,8114908228175091816731683081603503854017410203042050,153322742279543312832401828263393909416223485991085,63392646074972010100262915260618191994568317080363,106558959469932076060678390232696206263222098290861,93581810179695971800615777733955837192132687302658,19371432398121792527674891941343500522500282204033025,4117919016851935986979683347063786592845527081030670,8094823724132815972953831762680483530579787196143718,15396147945045617297503196767666733670183734736910879,23348653326647681614139931513192558810876975274879064,16041467855324338025915429767747235439893953414928385,49441164685648040591859311828123616745733269141833,22180188655171257845773661802059265595901178825385985,4121480300356574183646422252691638978939144726645210,26677931211073541986329306681101742263908549305831682,8137665893733737399659144934531995126619326906722307,27980957908914161703491206132515110737309155226644654,6783059866971264051122555553743899606402499909143126,46836582595481103437112840951444807988810632052881,26665302907925893697285179834400148227442551759572994,7436190612404228459523333620958189244325272688556034,37928959022212482231449151893055993631043581632555167,93586392976146129376364218432797867121356375591723,156883088694107291122694810323614629262374939398146,4770364216380409209418081014341547050185116943912962,16047336528020983070242358628482182409737071317168230,24658798199812743189624141840818166947770074035919191,10148693898164346984858252367794032602463550867073453,16751138067447850956841756639573191611518830410094923,31532451151521382147860664229329292295305958791876611,31295347543439090635737009839660471781298420366622721,48457951079604701577952431894523573388747623164573,20016753098449132468306373973775932952524139557761126,37934785048688585173260716402856203243159056284475820,152024732117071483913368884313774124799230610512683,19371427813538298716186286717154721739819689222081025,101049158955219997264246336765992278356157216387073,158833166207392423039271995456936546730431479692231,12072049208372158803024395909418513948614005228749611,17491278602960150419916855430022797130481959203508482,3462526407893188972202007465300640581846643285142135,4115611483885681175552393332809828919505447206355018,16049278377022527377684410778392544070735618715598936,93609231189286149705657419581314841815584022667352,93583705735709423541189965831842027535736944723970,142634565474409566827126285142785096461731577729026,26657812736121387867131107595538463536052443623403622,8094823697033108429477985644733202596784222129009210,10101970873213975903549805288547640319593133294373037,30633104458391987378126407767107621221504825883748568,19371428763100326572942551172241043744105013715145586,26670813823477864372169096969459106945926943930849282,102994812013951997147545508559440896264601246952093,8090948879215082304688824870725689626171292654768130,23344771190622775560887698749102376313106367514679298,8749898051904989057613917339919277533571190044291571,140357136171887134302708668462838270119508984584379,97486738494867395426069082452594359486992841970234,20166872917955564865200471381553528008797699607713794,23348653323940435476918922371542350930475943309871524,49213013974719280248826838021635835158535119488129025,12720981793600408200402129499045854929689734291657033,146518573525402331832968882638145060465733420892432,12066228111831482657333504986115037566351379761930512,7439751283187097049997850095306465936936981813328130,22182081160436906307007785855695127964598565647657077,45228659220302501563976124320981708268391526769362945,56222163428157243286876076962311816319490409338883,6129607836268625899159589113709841402384123930931614,30180123027663109103897898289200520288957322445985795,12820707102578525587841938820774888078941612824633347,8094831941181957995666608262058626301285599120963587,16041514305679423789803881351344887061442598196945310,23348658857617727063763428723912715661128087105440087,37928970731035179716503133349454139604714958160196083,31395072221010871345715606029778043530434358636710614,19362021293242332376722587628071835598903035271231489,23337332219931017851585309510570430548958311769706910,46794556841154360734983069314194296792737602607603,4772671750378479928274473921439639077276885683539970,30633153609234856785136712910276954700185800634740838,23348658854521950075542309463652850332946964888423055,34718840778986249393917429900076150005193810258139635,16096065629895307501687120664240250013166719299171046,34625261053157417562224039840912708376617774680639489,13477698215864631445984688671058341852647951814828772,55309374034091356266455073959919432486386099296544,12086623159237235719234645482331944574346400938013158,16088236686146942217487078713577901725849599691198467,97497508820492951692082409453715569807802538920280,146198713861401038751716994129456883976609211731970,37947410469233866620427455193698924112979335275614466,27325885159774090782152232720129868394290903445934082,4136379483976104780821204980316420890689742842106440,27325885159774091115458774070475938118854258158295950,46818340591350453059306962741400262357484522445384,25407458434742148658113799403152372795771848920928257,115626576273295539475697926726879242803693913905226,93581810177356530528060892135557898229450197176322,8749899001085518509117662542511416321971721016940545,35263141187818590278257644969542133601571598978373819,13422501954793334095294344873640135121295155520868610,12074313939251652916910062852637356705154993590634783,93581810177356530528060892093646895701051612424365,53008324974480626052982612564421702427897554274307,31381440734339875958035878578271718687603624468199767,27513048910737343800748154024875271277736133960665759,26062524852018035405964886671073390935705853952563731,11551779245907802434531553436068256296478257551772079,32847211458471359205679520109691115306182925336185079,16049278532664733779628240952214905337747562645424131,93581813732626700118052264609980973390342413531479,93581799021539948199198090413566011873222195152897,140349851424365567079830873955919408785085733801986,8102268221003709895247140877162022628419495235424258,30648039177780231457111056975195925887963930143408301,25501034825211996851029184709082136686796492578494637,46839293459192303331262161817103577276917446936579,102991180466086261431228938624571024864110944194561,23337326678656017407322188283975489771656203395403778,8094823708183483688037988902050694180079987169692147,162717175495988945496410822780806353242215493931266,25410375419821618644528412102299843823660366338081749,117561466972714013762885848435267181366013325215745,8749898208946774322874225188622702195612015329808386,30633097176730450673144815755325197668692911959955459,20026504989454063621786743066431662471341533818200719,12720981792598616912231993844836625629186059822700972,41904246487823877671093391840478500142534062474529040,19408818529262360974287169566626095942084369091398528,63674916368519263313668616100056684885585900341663,28723439778372672091875890920009789020063489125196516,16752764172044682576365025498550977883849935653177345,20821625628569315245151344780110027109876428811481446,3462526563998405456720717515347177393504853282034109,155034025908277524584496225639993845279152478859267,20073295889740672952312910486506154386839936221116417,46546246698646919423461496952577271808577973334665645,97493241401337587911583996759501032266503809725411,40691518884077224192381788661631568446685410594914307,23348663281217723841147302695289038389781686459680769,140349851421573157114551765130783173006790318100979,13434837480661231345398158807635381628801403242680322,42558997170142574011793283083703358022869111404034335,93558964457700201837197408762167134408989319629384,20026504991774561289952015598417749738510385301252269,6781424207675152126465762695001148167439731495279020,23346720645102451852570613653000720555226312520767633,146198713861626400381281813743573375622016832346611,4115611484168934196597411087391738886476271971498072,22737452730393585395268656860806004279230676726890584,16049274719700314821789553131533810916812858959278566,23348658854525243570207519042552518846384273114184023,46815653354345408910366731050846637289986190219522,8749898051904989204241795238805023643281683900272641,4772671750376180586921474979187554825059780341913787,157253216481306501298564877587139686203697488146435,45888924426331503163186062307980194233722534535690527,93566424525575093319884737781793225388292326124600,34720469580032208116587833098787527791122033253784051,23348658858543296058801136096505177948845429604745217,35263188424896483397078297063409090097785648004993026,46813746639839691285279196511598503679835304571634,93583705740695747175010181688478520636079515635713,27322002253910466035459655932115896205880146646622636,12066228902968437881762394658898276756294010368311880,4772678228192501231346961244202914031716941232695979,146198713397294404196918590569121351011408497815654,93567196056936699308408164110809433521287777458675,93588291714093325081345105058967239218985336573954,93581810177356530528236370171691923459728187330562,57870166198870372854783154929523871765395706744833,4117599157187061689888506165469797910194038141562881,39257564691818628897212286969113521349570233869975640,97493241401337587542064410125258160047448710453506,140349851421574187785451878053610481319671431698434,54633326776042205663086407660016585890382774477540,13382202322049092327396303575683273535234914178830594,46796331231306728137283148906517621211989117825310,13475779059885951725378732459004021398191496392669471,6800252976641208495641745785392180042110194082709507,3462526564853612343768245055007124922059654487583365,32036186016936721118091064779086745812952532849268810,12072052073081002484920922618436774520225408129118209,140349851421572824645293542047427938924193345992706,8090918747351312101706325433703095423384287564534174,41924646907000924305796956823343451224886389684310018,157258593585157586850443959908012674601186414825475,48462541073929888330454781551668044964713510473729,93581799027212557746563314964509977325287143641190,16049274742001060461351207499713571987873077274175490,93584654916163592050040692264392509860449164083201,164659185932103773033429640814027912130597528918203,8090895912782705946457949227746593451659836610489386,4772671749826587401490345979060042942278847248208286,140349856290293699114377398240023107059906280370264,4115657944219996480407197787382600338935883763814402,93581799021537915576603606451590273787661887184897,140349851421574206470648031711528039215367456904234,8102268225486736012098044342680170607894733327962114,27988086205214475382250103826293223624403259412128243,27967323589655653107006461505505306677987791886004638,16704351124382883673365967356933324189468414423773782,66964905504904761188711009091594391894350236752229,19412052973980395537728515670416268096602868134560824,149759231702316981932451553899436554549702975383967,52670669404541747862176902071475088572135833079810,93581799026983929964648491132351980043364208742658,16049274742001060240462333659145585817459384537726978,19380822559968554052487556261373087765776675381447000,93589239958775099217396089334621259404253028391411,10101925188812453791479712803097044945140053346299907,19421467588983401719508515050014982963719704519557265,46790915536713377415203209604391651080691467164063,8749898210722516345705284710834335800956676535750658,4770416369298594961149329529429180756076134891116731,7436194262139005501860745086515960100078258248222822,46839617436020107115346720023998922908934753986719,30180123001854382276693393055099470312279630035643053,6173452897403734057657655164351987809901985483991685,10808695223031211779497192959976575242573816791042338,142314704420736260857537011499155064681494972152039,41342984993320801504625445108702429291652694390521944,4115658100325212944147948708337006965416182022906740,5473240271625506556814831693413500955435693731078232,3460905210619565959364706933429782131713988666329804,142634563311880049529584421052161022317007879538762,93581801270122635630687454185641728078365621227521,148140718967520884879647693502593950799177269121197,20026500230565460852253077087982119318627992024675129,46534257826853755392572269889421513599346957945233836,54607299567644022139944013331140029499687196104707,46790922598819308497961780549598989004142646137175,46556945015921863061069722575736055725442464090803001,20016799707464160762977561187393698117843034511972525,13422502746856724437105768952198655363931579831290284,26049833461136792769661767379104236362339804468218143,140359032661248469362182255918536565050119166192173,32847206839961209263504691529486902741204049925771266,93588288539940052333964981041990679669062450022401,31303110034218239812208631083759182416667805761934293,10803445516106880408174847317451729120272552255875075,143621741803937111687863570269463984787697376815335,45879527930687070987747995805788512552871281004851686,4132806949195729329714593509063667410805504652347394,23337303844933045792854665100825079013244779731708658,140349851427017674985488689266807428004210253240322,13568375690276635354450598309586426219860278171148506,155360404969287439062374372639766175417513129410850,59221450191158624807020969363655439430122368032769,8749898209022997573064515382996889288696986902845798,46801988395711717072359508214495830571566410094595,31303104333595014384688593465421618182065978317183971,42579708443887327110001758969377671026843098102602397,46839762004114838010530712527236493990112278876161,22740377955618821354633075902628938853856407959113901,157896438738906342997612041213322019831319923120955,29370410989600963006835666678940800920882509130502914,46813746637840936965317670278933936186175826954854,117884805482792026361352873301625627620455493931010,42579708438943932534221590559881423399296584495665154,99427796674523482739779208052990815394681693988865,117879263747610191367685525509972882321598381559810,4772670646489293167186962253201837246005124558809346,8090944773873404499803612021055891171586366224150529,10055156030756516738243444842383818304394625288509613,4772670637962912206091352574329101683224394837965015,150082721759228452087998075071993088696489361807462,93581799026981273328369693176219227959684546838529,140349851421573046931223509020188609196618357411842,93581787876611333511646392609058021939937432191234,27312596678690927218778369068143813904439222743339010,20016751192191852343765608658274082539049972402229251,4772671750376406573430459629677426115581702038184364,26070321893931233143574713768525952488034202118264934,46796309698239138993887877266824531098303252752387,16049278531270256640094125605251079879550909427980886,12727121668219322262218309972914148433133469798940930,20026504989449752159149383363420460111007186105141464,146195857972670492702901499601413344372527291929004,20681575533294889971740392931501265439588615465209858,17406214619328361967282160003138985944309310387568983,150468101868777505526371480271223416894837226185076,4115658104038526475673454094839949687153523027732925,19421467585956250152034212988186468438890168132307032,4772671749831460073884883462883025869972136484931585,144257813180156073199459998604902845117509440581734,56546616971183720825127994387184559944771968176471,6800262163775108124461430127357771558393463858794497,16696217575845776009131584194512489808528790643546868,23361933033312305951865961552183573082993018345099266,35263188424896294112880016106420313284344213930860972,6789546865782912824667456168394125500783221155039986,31958176785461381838511943897384169528839793179045891,24003731451271137212217754359904851831803509956766253,67550707832545349922892000554039512056701299722243,8749898209022997331622769025322406856266780451304334,8096764778520745523544682801378571973326451153164475,93581803970604678661025803217031449694172028428289,93604639470905766704995548134278984673450791014402,4772670624188547840605142093311855760085692694140930,38602809113559921801668942915447919359355933650268262,93581802273501796021759066441033763332696869321543,13422501631274072348490216624458314822711310832809987,35263142750344965941278098918736514264607954776885535,93581801732909313017571750000727110089925613064946,46813746639161251238297301862505266521783803058178,50515391147309898194474641767460499899757966900128413,6179025341865296528591690056984797540436258297332792,27979015902110298230352333046424407579572412627290115,93604636383864447094836259960551399100539294887939,39893194375666315082650160895205576834309248335743560,29370413206979396845362336087659793073110487448333141,93587342156643458870325583447443920951171048778356,23997902570310392123215320069653573827033792463769603,4772670634794202804026811322851039879992281693251586,8096764778521878579046593711054932323620204778303590,31295663611901697899607495537710590380665604514252801,163025967244804220368122536091144893790107635903133,93581787876611333295485349480790948008701899140067,27980957907679165153068074705058059459859477395643193,39257555368332486273019913093137655515503035306651651,152344276635252975688822587826028939871637339117642,8753458546144447453586373842855102116860084551477250,49854789546869566490261150402093903328099985707620539,54608247349314960167866606395016970809942478952450,53325175520299421281831753772591800565383960377345,46797100291234538426138654520851751529426014906725,8749898208010016603319768430945683003137233501116417,148779176296016544645659706964768161562046222424251,14084060753560284027332711786207033494955987024189811,22974331658455443630123780878626202217957838971183476,8796689108226000395873063785657243226269718061761003,35375532964187153161240115213639960687119308202336259,42018227763115784527596869184736854115119424263106989,24003725740042254825669581332448463511748428890643330,8749898208017683590398821419923107188202116092004865,50528336290092978057116182718418494180965062973331643,16704351125313894124055922544071930177537360735092737,27312588297621342106514909543863607880611361825958245,54610142912241582313269192719702348774109651933186,4772671750375911860472874912384398775568042499422209,16793706833071851331994407559153115947925455539220582,52728249915840294795015939470152218002077415848295,8749898213421674388979027581419639440667967627147623,93581804433387519970427695250595059421977053092027,16041514303823709409677051242404880040318170560467202,27967323587951816133944437961687455124482538854156290,12726804964186648164903324535743508999121105630620317,8749896157354439308247186671063436452691768431378704,16049594422877684209046706424252223303408190373615617,31287875606122207320462724692720273129630135483050327,20026500256417765014241218177526559356786703985545885,24003731450420017239205031719794409660016519136763905,42018226174879143068028278508977115657397751017114113,36011477441702790281015712322589450966247078883231960,10756676828136551887010511926269889197502073173889794,6129606386719009427227340902692818946491784567927014,4770366110167897385706305711489370370943607481047171,29384677899775621879634274392104491329344286736199782,93581799026981272806731483953866625674489685139457,93604636383863801528983584536378312470909616656386,46534235004676456988853217284725604765159664004368386,20073295891288052700143251392586889805103288512707144,10119802750010209218675617031907143016705659027126701,14123977089915951453760297428292964930626195122647656,6828205786249833361214941887116391151869603927912750,62144159767276798998029430138166600002186338554002,39991626589791902306030828546203543737068337503734433,16743039855131865655352552732043771535508842238450519,8090905259957532100452769153529909842953771046406502,93593028847121021571160690012248892486175506271217,54607455672897648788841955729453736168715261582392,4785945926459505273737075887378549382667731579441495,50509565117827632251842564028190000078599136487878758,8749896134041013785643284089687397892244754049010177,7436190612404228459694550047261671760107446294927547,142634563311880049844115274484114115619957717862559,29384677922082145842356663492234712820905662105202790,12085324350437990337256096555302831227029301435041793,159791645182607633253454087221193330644793960663213,30039757487660137035485062008832287725972429442767701,50079305384349525686331731090375510127901213749249,93591136445908314910367759423488033236398149122405,93608439123704833652672156929233921134702417154050,16751142025056773419308247403649555109475432957741058,93585759343004265318922374004416878362872606363651,24003725763731126664322281996549371353612819825168386,93581799021542071956363695835837247837054186991617,140349851422705879877523841408615292117265439264770,16041464830163167854743562736014696833061137277784066,116257910368696885168424829681919801435087708361047,93581810177356530528034428569990397148396863363074,24003725738653113556555700206644637655353278983049217,4772671749831463708483810225472022653069723553847809,54604612326299622333239461591673074496797556289539,27967328182911925268312574373800363666537457406447618,16704031266728248743329489339593989715318698959553110,12066203223192379211922612366171209280868069197687141,118198967225331809421114909158568465297233917511681,50515711002497640504804679119492464563935368450150402,60430626258460058825735774465540320223675233079299,4772673491146166154124007381300941026625315580764588,10761906889573323526248242536994219456890808767295590,3460908869728378306460711726754914372495035863609347,36684057610308613215498152529841595288617832541063242,14224432013703492246516609558460750645025509278777347,8137711085960108107320200177921360656144092236880334,18809939695526803969031099867596877470255324887779787,4819461512551667205161017657507739006736855156195502,36684056486919199873831641641084375814780971949176935,29385004754137597427572257257137571352819887899007760,13382196948648269390959965371277120260083186300623064,46813746637839556227576432131010050916554274511134,23384053818716521093682593451711271107738921974370306,20728363553616403380341519595863811685010778701873240,27967341026201962282037033668132079931115210670139393,51189244064208650588925605974983170809065613266958934,51040462627672115700998014276557621426218929754115,23994341284551947039453076660275480341107174772605115,93604634991200172155109457401518191018018944145921,142634563313236524426543238841029406970184027054692,46790924141311302607084867686656969780553010327654,31942609624919911791344176396848756031088217469839789,39912317425420263052766674820279557168347725355495526,5425117895447535294115840597905957397204239646370645,12066203212041741190166422304500041144169855988244596,148485009877663706303202589882871165543479605467479,62731528483166404405330898491257296969105154832884,17397788148641274933101319894405075832785246610930517,93581810178563802143103187310673664458687718686936,112704838009411746826145927911733582696471787999233,8745696391815671227174737381089395074215395515699202,43321557536833029709888110769518469621685813260585643,46843432267191858686575696879827528437070464208899,6177682466326484062299194827406190225910217577257307,28622076476655449109338019281082982691162962747115521,93590344384932033465347823328726082613796488436324,20026500252403649306761520595021325774050810948431974,143944613538597763508183672815893994418832991727617,8843480007025912264037502601710603665046567630731423,46841502311999942057422749853605168414205548265776,47212006368620454318088829664616092217178207355464221,93581802736511894183702247355715955535236172001878,35917895642674908346229916263417746956723888689516547,4772671750376180715007510756914815229284401798941440,161734749622642661340545332903499753309701809379430,6079916772917676346626153841185726150555744941554022,3462526563998211389451111273291773558747094109597826,142314703647237445804052323676704864312784995897418,17397741538062913221590195090608729908774916877107288,39914249161419140143680066741677396097522441650938228,116577613846417838996232758412104091270761290926083,4772671750376180494398826713113441648359037005205506,12720936121673526374634077237477380999417824624513027,47867090202225378357667293455493099773161335410950416,93581813423874174560790108259246566627429224283135,20039767926591189952911951501909837155151684407660545,12727121657531276447060463054244015981288291199791702,28622125297228718164244480280572291952110040110366992,24009877325406304564703112230244455107544949827019364,20016749283158773072137675026910853819635144408258563,12727124667669814651558521307281486209241435867328514,51819079128763332405997430196698009699027970609387792,46790915689160449227453119254794636087807505865727,109137843654962434676236150740445172665528445046786,4772670646489293167132981516724109431775396894871554,33345697819330631218181357011267654648067509557661697,49763410453614943797630800042257174623282553424031,11411429717536393962142509433411368147185020197673091,12723560516494741352589444293448125312937205657215220,14130850057791930806159693355446547316438319612971209,52043193721039063181029228381739031617233536162094,9404970802211885091776853825984537513072427061045549,20671552597169881908011636308065998734997958453893548,24050522347141534774197210218586019153131248711139770,27982892330534140021873231855049704608194720571593218,17406214619477628954233409465288092904999375243053897,36011473001687617575406808853926487482160562744041688,58191611458237162556303786502557453248213324455937,32603224219815588442487413910111075032369908765893220,62136670365096967045089682648456375707055248755385,14084060753561081265617480786463447867721329829949670,48778598395275360840333912496506552441116883130369,101688578929451189491556984972435919896258256486488,114636556984340742664522325597980352815848438632449,142639616898238263122043731815953068095754786190406,16797932925267355192857613677450231570623713176137830,46839775088234573971242105570940752624026749245799,17397788148641275227728655134717638601769391178913923,7439751260886351649273936595712916049179326233450868,16041473374974628658821269933274329024190462495619231,23992056576371435526932741254173908817188895684825516,8749898209022997572946905817686857028364146982261334,49098457983694993561861038127928855889828579907771,4117598209405622480768382428172650851007916494639206,3462526563998708425898127451916062180734548053074436,8749898209023223652042457926420775627427050382577738,46813746637839556389386426779444024973089262540987,27992290074095798658847568131093368182599227268927916,93612231177766919753466697757040615511774477857366,4770365318104505341027663196526190369251023543863298,12727124667669095041329976862741873847083523517919334,32597405009545368923685779800463283160339883328307472,58808481203354525108263322122200563236252861717177,12720938665201448632916482278901289915925239408101805,93587502815698704621732724770028027464986093191440,142634562772872650455982953188891796101337735763970,13382197260858702170388689352777184328734066122109158,23992056583812281049112003624177450535128476753598977,56574851259712882965966709083873968804251333300225,12727124667669814299952175757247576396387687477573734,20039767947879252169029869896868068830067371665610754,35935410822183849684387615778049552447269588822044673,4117599157187481818143444425954448108710145002308352,42652496790917110888978741524633939282241465375440899,93585601304037622395234785599350717424155581657089,12720981793600408844561554487493252124729109698666498,39912627784890061162238473094190867987881526176663824,16704031422833465595156894478003805351549575993404245,144576567416849902672840789971457406185280565680485,16704351124378383368189963269586240271500617065695233,161734754714847677100737976402488540449154927693826,14084060753561081654849619604992722609104182989294166,142314703647237038135823428452912429894873911401019,16696221523458037489492479234935837399262527872104536,107198681428845758759281706609027989833378714823013,36011446038079150013982697938640869546257328606551110,8745671492025926678443349663449659880608932481028097,20073299059539926140497693057494014190844399197739195,93581787876611333843955057796768488140138061241033,93590344384254681465081320952934230126085013648454,71750618325064062262782119018295671054556985300994,8749898209022997331622795331554516622778674742039622,118518681865673532581576832907108578213224079808699,16704351126315685320062894534472369743718566635331585,4772671750376180494398826840043347797224329559147264,69819998213923205701423679643646119221279426695171,12738448293287789387664050733904195709934953744568322,39893194397972505462744546799378684021219456555974928,23395444215784300385451514327129591149171141672347649,30025164515188411599407499486713458694504484977807363,36684056486921654512547225870855596651299519070210548,23992091903143141182200547352606194385666236007379856,17406216044247426131525594632201197939544305380100098,4117599157187292975559772109037773469325051485200756,31474931635745052778434740352840395868041872483291139,10761907515915349627024764092772996104622283963881473,148233869812086736614617202120521042103780380192998,4819461512551667205188285459738733131292103563643184,11416979481291393536518551039973887367809728050837607,4115658101796176908138612897978954575244287409627380,17406210480222467299528578450555146763036906863200344,47188987724414919520169748097109940519248437019648358,16704351126316631268057361901695283789867446685405186,51830716939437086062454589052089850288632470270120293,4772670624188547840093248307737235026647572046184449,16063512285737991626532137744361710927950964475301990,29473060093916947005712901227470924515475857757581315,30694826756879445465081543882816107345383800197618294,93558967386851514898649141306081348673157137496720,14084060753561081654849641279521513548134842677042161,46798505080290547002301643441696851882831717079341,12727124666194956732903703430519463962980773832863746,4772671750376180494334986850437382633113543447707920,20681572689951196969327548096698889861825553663793849,52020335533470945712089997839611875709137734081225,9404970802212940239569009237456236019961706437996830,9404970802211353346060690519193967603304101012981961,43889863743655463761623398323382719191130798180157641,35917895638504407767798808654617337194387840543232003,93588444649053093387785057958972624323654528799488,46825922844717953471206048505550143000178847651842,3462526876361096022778948085682900179324876982966459,3460863061825346088769973660430818860009202460545098,13375685833218729961210720378462786851465848537894986,8749898209022997332802894479243382517725799989702942,22121362567232886054042791533198327618992869449144507,40641514784949703317881520474094348402376721712552409,93581799021536755161004465065594316955448603518977,14084057430750047073976919125586420021405052489607766,93581789347348941682879799042623472684990252804097,43889861847165423564000964304144479404820948226267138,51819037243791314162860028211618071181621295241498627,35935408137809263373882219002245005779588610465495567,6129606386719312491119663937996630991006870899005442,48138879218435988903532445067526706377543815272579,11463770380805986545454632515196327456232376469938236,31349896972556463927258091406263638585774281739737333,5425163879736655637772963544625452063640944948462238,4770369911509478074207592524125364834155898626640243,20681575688474086737462961733341070287768995620051046,72402513710968300771682522471708706181545942063546,28636033346991124948852710249807404689455973553869922,4788199105088432241888230263309642698179797610340964,50408660217266497321966308612773119354773192488963,20123673788469326803701036980024091374662386402523295,30773401325422064144457565061257926619345040316395950,24050524726122552773198637181783537967837751199170561,62692490490404452788744266728858178840333040751106,93581799026981272057183510496640191194358064820226,93604634991689676987770473222747154157959344322562,12727130352885731395975079933274407706564243797051394,156228600448238332077044365684908628220862559453456,93581787878007022754473004778688596434986892380857,43963979797376798851793769485316495526878567724365826,8749898212725495804142118929725548876605322317095852,49098457983429018091790232946094700158051848034491,16704347166000610932882919255128282356165160992976998,19457199668970607155010861681759268419560630500200805,4772671750377310889812931933872153897442092996428192,148801701289301238366379621231593853657751014611046,4117599469549946322973653902390281705637098388431220,93585759343004266435633956324248031256472136630360,46813746637839555751102365388106292839359405103106,4772671751302200339052487612381634957224196901441538,16704347180550022371439319129225064915930554369781862,36572685502770385514469063322013292276694531722275330,20681577582563546823267148993844469806152684880792334,154286593950824446675215108907055986098661373804986,109452786005289154688338847786507797710761135646722,117228564313603119843701591652106716325095191613442,148803285415709372300727066100263113306963102781443,93581813962240663607446668998052650783065689588368,7436190614724726494194103030424232509987512842719233,51063310437877351432895801362853853013408261697695,93581787878684929463508749490093746255738379411544,16704351126315687517477531411605130754288053236296717,16795328352460203434629083661680709833345784528009219,46837541995753914749560270257815322157935621781863,52499376754570300208996909087401823933727275919026406,37320937549187088147660049357313201945530248628015106,20728368485010763483621775432859264700976467384267550,152482910239956214393851055270336651662714977767427,19465014197612846304778209228158998369084023444202005,28622123400351891007892040580689171529406428551872513,145878852884136448093102004397857936879198740154980,14130856896309867758382329784797127531820731177754812,32800412773203391498476418978118720207294104249835822,2152381689983395457971926158351760851428802878105601,25593633996401396764286169047659927508386747336628270,21336645102267836097713071563027893235433438173590094,37245556012739603611389206966666175231852137405075813,51038399808249196998982320049875653084606716477443,12720955945565985143523368577851247739958502485078203,10761911001344828080821114385214517016691759724601701,93581799028417539045812059651900248885081594460319,93558963063903424231452284754262093258736301277187,99750523985134164492501988089157309414091813556226,46813746639235245146513968049985094208310141261826,41222782471384801578839177177738088316558744356247739,33252155846580251598576460974830577601971279634837606,16696240387950223964921169644388778175269008861825735,4796295671319658820990987987854828201735456718590309,29276830618517254429493027340660680219067134660259843,21334389417807090087160733070598983748745661709697480,4772670646489745325818050958044287690197977282910664,4117599157187061653488570641630619623776579750408195,46839627899934361194572183064694097721379464069208,4772671750376180494334832950507776513338006121517657,6126640097692132637905543624013591701203162153097318,142314708364303926880420660700147560101997636229251,7439753021784571278303564906744706506687311266187352,95865407030405171691726682383128387413510451718374,2597417087993286585405183889889281]

private structure PState where
  cur : ℕ
  rest : List ℕ
  ok : Bool

private def nextCode (st : PState) : ℕ × PState :=
  if Nat.beq st.cur 0 then
    match st.rest with
    | [] => (0, { cur := 0, rest := [], ok := false })
    | hd :: tl => (Nat.mod hd 2048, { cur := Nat.div hd 2048, rest := tl, ok := st.ok })
  else
    (Nat.mod st.cur 2048, { cur := Nat.div st.cur 2048, rest := st.rest, ok := st.ok })

private def checkKillCode (p code : ℕ) : Bool :=
  let c := Nat.sub code 3
  let k := Nat.add (Nat.mod c 14) 1
  let i := Nat.div c 14
  let d := Nat.pow 10 i
  let q := Nat.div (Nat.pow p k) d
  Nat.beq (Nat.mod q 10) 7 && Nat.beq q (Nat.div (Nat.sub (Nat.pow (Nat.add p 1) k) 1) d)

private def checkPreCert : ℕ → ℕ → PState → PState
  | rem, p, st =>
    if !st.ok then st
    else
      match nextCode st with
      | (code, st1) =>
        if Nat.beq code 0 then { st1 with ok := false }
        else if Nat.beq code 1 then
          match rem with
          | 0 => { st1 with ok := false }
          | rem' + 1 =>
            let okSelf := if Nat.ble 1000 p then
              memList (Nat.div p 1000) (Tree.lookup 10 (Nat.mod p 1000) byMidTree)
            else true
            if !okSelf then { st1 with ok := false }
            else
              let p10 := Nat.mul p 10
              let s0 := checkPreCert rem' p10 st1
              let s1 := checkPreCert rem' (Nat.add p10 1) s0
              let s2 := checkPreCert rem' (Nat.add p10 2) s1
              let s3 := checkPreCert rem' (Nat.add p10 3) s2
              let s4 := checkPreCert rem' (Nat.add p10 4) s3
              let s5 := checkPreCert rem' (Nat.add p10 5) s4
              let s6 := checkPreCert rem' (Nat.add p10 6) s5
              let s7 := checkPreCert rem' (Nat.add p10 7) s6
              let s8 := checkPreCert rem' (Nat.add p10 8) s7
              checkPreCert rem' (Nat.add p10 9) s8
        else if Nat.beq code 2 then
          match rem with
          | 0 =>
            let okSelf := if Nat.ble 1000 p then
              memList (Nat.div p 1000) (Tree.lookup 10 (Nat.mod p 1000) byMidTree)
            else false
            { st1 with ok := okSelf }
          | _ + 1 => { st1 with ok := false }
        else
          { st1 with ok := checkKillCode p code }

private def ps0 : PState := { cur := 0, rest := preChunks, ok := true }
private def ps1 : PState := checkPreCert 5 1 ps0
private def ps2 : PState := checkPreCert 5 2 ps1
private def ps3 : PState := checkPreCert 5 3 ps2
private def ps4 : PState := checkPreCert 5 4 ps3
private def ps5 : PState := checkPreCert 5 5 ps4
private def ps6 : PState := checkPreCert 5 6 ps5
private def ps7 : PState := checkPreCert 5 7 ps6
private def ps8 : PState := checkPreCert 5 8 ps7
private def ps9 : PState := checkPreCert 5 9 ps8

private def has7Aux : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, n =>
    if Nat.beq n 0 then false
    else if Nat.beq (Nat.mod n 10) 7 then true
    else has7Aux fuel (Nat.div n 10)

private def checkSingleAux (m divBy : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | rem + 1, cur =>
    let nxt := Nat.mul cur m
    if has7Aux 170 (Nat.div nxt divBy) then true
    else checkSingleAux m divBy rem nxt

private def checkQList (r : ℕ) : List ℕ → Bool
  | [] => true
  | q :: tl =>
    let m := Nat.add (Nat.mul q 1000000000) r
    checkSingleAux m 1000000000 13 m && checkQList r tl

private structure Mask where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
  b4 : Bool
  b5 : Bool
  b6 : Bool
  b8 : Bool
  b9 : Bool

private def hit (c s d : ℕ) : Bool :=
  Nat.beq (Nat.mod (Nat.add c (Nat.mul s d)) 10) 7

private def buildMaskAux (r step mod : ℕ) : ℕ → ℕ → ℕ → Mask → Mask
  | 0, _, _, m => m
  | rem + 1, k, cur, m =>
    let s := Nat.mod (Nat.mul (Nat.add k 1) (Nat.mod cur 10)) 10
    let nxt := Nat.mod (Nat.mul cur r) mod
    let c := Nat.div nxt step
    let m' : Mask := {
      b0 := m.b0 || hit c s 0
      b1 := m.b1 || hit c s 1
      b2 := m.b2 || hit c s 2
      b3 := m.b3 || hit c s 3
      b4 := m.b4 || hit c s 4
      b5 := m.b5 || hit c s 5
      b6 := m.b6 || hit c s 6
      b8 := m.b8 || hit c s 8
      b9 := m.b9 || hit c s 9
    }
    buildMaskAux r step mod rem (Nat.add k 1) nxt m'

private def emptyMask : Mask :=
  ⟨false, false, false, false, false, false, false, false, false⟩

private def checkSuffix9 : ℕ → ℕ → ℕ → Bool
  | 0, r, _ => checkQList r (Tree.lookup 10 (Nat.div r 1000000) byMidTree)
  | rem + 1, r, step =>
    let mod := Nat.mul 10 step
    match buildMaskAux r step mod 13 1 (Nat.mod r mod) emptyMask with
    | ⟨b0, b1, b2, b3, b4, b5, b6, b8, b9⟩ =>
      (b0 || checkSuffix9 rem r mod) &&
      (b1 || (let x := Nat.add r step; checkSingleAux x mod 13 x && checkSuffix9 rem x mod)) &&
      (b2 || (let x := Nat.add r (Nat.mul 2 step); checkSingleAux x mod 13 x && checkSuffix9 rem x mod)) &&
      (b3 || (let x := Nat.add r (Nat.mul 3 step); checkSingleAux x mod 13 x && checkSuffix9 rem x mod)) &&
      (b4 || (let x := Nat.add r (Nat.mul 4 step); checkSingleAux x mod 13 x && checkSuffix9 rem x mod)) &&
      (b5 || (let x := Nat.add r (Nat.mul 5 step); checkSingleAux x mod 13 x && checkSuffix9 rem x mod)) &&
      (b6 || (let x := Nat.add r (Nat.mul 6 step); checkSingleAux x mod 13 x && checkSuffix9 rem x mod)) &&
      (b8 || (let x := Nat.add r (Nat.mul 8 step); checkSingleAux x mod 13 x && checkSuffix9 rem x mod)) &&
      (b9 || (let x := Nat.add r (Nat.mul 9 step); checkSingleAux x mod 13 x && checkSuffix9 rem x mod))

-- Soundness proofs

private lemma memList_sound (x : ℕ) (l : List ℕ) (h : memList x l = true) : x ∈ l := by
  induction l with
  | nil => simp [memList] at h
  | cons hd tl ih =>
    unfold memList at h
    split at h
    · next heq => exact (Nat.eq_of_beq_eq_true heq) ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

private lemma checkKillCode_sound (p code : ℕ) (h : checkKillCode p code = true) :
    ∃ k i : ℕ, 0 < k ∧ k ≤ 14 ∧
      p ^ k / 10 ^ i = ((p + 1) ^ k - 1) / 10 ^ i ∧
      p ^ k / 10 ^ i % 10 = 7 := by
  unfold checkKillCode at h
  simp only [Bool.and_eq_true] at h
  refine ⟨(code - 3) % 14 + 1, (code - 3) / 14, by omega, by omega, ?_, ?_⟩
  · exact Nat.eq_of_beq_eq_true h.2
  · exact Nat.eq_of_beq_eq_true h.1

private lemma checkPreCert_ok_imp (rem p : ℕ) (st : PState)
    (h : (checkPreCert rem p st).ok = true) : st.ok = true := by
  cases hok : st.ok
  · unfold checkPreCert at h
    simp [hok] at h
  · rfl

private lemma checkPreCert_sound :
    ∀ rem p st, (checkPreCert rem p st).ok = true →
      ∀ q t, t ≤ rem → 1000 ≤ q → q / 10 ^ t = p →
        (∃ s k i, 0 < k ∧ k ≤ 14 ∧
          (q / 10 ^ s) ^ k / 10 ^ i = ((q / 10 ^ s + 1) ^ k - 1) / 10 ^ i ∧
          (q / 10 ^ s) ^ k / 10 ^ i % 10 = 7) ∨
        q / 1000 ∈ Tree.lookup 10 (q % 1000) byMidTree := by
  intro rem
  induction rem with
  | zero =>
    intro p st h q t ht hq hqp
    have ht0 : t = 0 := by omega
    subst ht0
    have hpeq : q = p := by simpa using hqp
    subst hpeq
    have hst : st.ok = true := checkPreCert_ok_imp 0 q st h
    unfold checkPreCert at h
    simp only [hst, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    generalize hnc : nextCode st = nc at h
    rcases nc with ⟨code, st1⟩
    dsimp only at h
    split at h
    · simp at h
    · split at h
      · simp at h
      · split at h
        · have hble : Nat.ble 1000 q = true := Nat.ble_eq.mpr hq
          simp only [hble, ↓reduceIte] at h
          exact Or.inr (memList_sound _ _ h)
        · obtain ⟨k, i, hk0, hk14, hsame, hsev⟩ := checkKillCode_sound q code h
          exact Or.inl ⟨0, k, i, hk0, hk14, by simpa using hsame, by simpa using hsev⟩
  | succ rem ih =>
    intro p st h q t ht hq hqp
    have hst : st.ok = true := checkPreCert_ok_imp (rem + 1) p st h
    unfold checkPreCert at h
    simp only [hst, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    generalize hnc : nextCode st = nc at h
    rcases nc with ⟨code, st1⟩
    dsimp only at h
    split at h
    · simp at h
    · split at h
      · generalize hself : (if Nat.ble 1000 p then
            memList (Nat.div p 1000) (Tree.lookup 10 (Nat.mod p 1000) byMidTree)
          else true) = okSelf at h
        cases okSelf
        · simp at h
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          cases t with
          | zero =>
            have hpeq : q = p := by simpa using hqp
            subst hpeq
            have hble : Nat.ble 1000 q = true := Nat.ble_eq.mpr hq
            simp only [hble, ↓reduceIte] at hself
            exact Or.inr (memList_sound _ _ hself)
          | succ t' =>
            set p10 := Nat.mul p 10
            set s0 := checkPreCert rem p10 st1
            set s1 := checkPreCert rem (Nat.add p10 1) s0
            set s2 := checkPreCert rem (Nat.add p10 2) s1
            set s3 := checkPreCert rem (Nat.add p10 3) s2
            set s4 := checkPreCert rem (Nat.add p10 4) s3
            set s5 := checkPreCert rem (Nat.add p10 5) s4
            set s6 := checkPreCert rem (Nat.add p10 6) s5
            set s7 := checkPreCert rem (Nat.add p10 7) s6
            set s8 := checkPreCert rem (Nat.add p10 8) s7
            have h9 : (checkPreCert rem (Nat.add p10 9) s8).ok = true := h
            have h8 : s8.ok = true := checkPreCert_ok_imp rem _ s8 h9
            have h7 : s7.ok = true := checkPreCert_ok_imp rem _ s7 h8
            have h6 : s6.ok = true := checkPreCert_ok_imp rem _ s6 h7
            have h5 : s5.ok = true := checkPreCert_ok_imp rem _ s5 h6
            have h4 : s4.ok = true := checkPreCert_ok_imp rem _ s4 h5
            have h3 : s3.ok = true := checkPreCert_ok_imp rem _ s3 h4
            have h2 : s2.ok = true := checkPreCert_ok_imp rem _ s2 h3
            have h1 : s1.ok = true := checkPreCert_ok_imp rem _ s1 h2
            have h0 : s0.ok = true := checkPreCert_ok_imp rem _ s0 h1
            set p' := q / 10 ^ t'
            have hp'_div : p' / 10 = p := by
              rw [← hqp, pow_succ, ← Nat.div_div_eq_div_mul]
            set d := p' % 10
            have hd_lt : d < 10 := Nat.mod_lt _ (by decide)
            have hp'_eq : p' = p10 + d := by
              have hdivmod := Nat.div_add_mod p' 10
              change p' = p * 10 + d
              omega
            interval_cases d
            · exact ih p10 st1 h0 q t' (by omega) hq (by simpa using hp'_eq)
            · exact ih (Nat.add p10 1) s0 h1 q t' (by omega) hq hp'_eq
            · exact ih (Nat.add p10 2) s1 h2 q t' (by omega) hq hp'_eq
            · exact ih (Nat.add p10 3) s2 h3 q t' (by omega) hq hp'_eq
            · exact ih (Nat.add p10 4) s3 h4 q t' (by omega) hq hp'_eq
            · exact ih (Nat.add p10 5) s4 h5 q t' (by omega) hq hp'_eq
            · exact ih (Nat.add p10 6) s5 h6 q t' (by omega) hq hp'_eq
            · exact ih (Nat.add p10 7) s6 h7 q t' (by omega) hq hp'_eq
            · exact ih (Nat.add p10 8) s7 h8 q t' (by omega) hq hp'_eq
            · exact ih (Nat.add p10 9) s8 h9 q t' (by omega) hq hp'_eq
      · split at h
        · simp at h
        · obtain ⟨k, i, hk0, hk14, hsame, hsev⟩ := checkKillCode_sound p code h
          exact Or.inl ⟨t, k, i, hk0, hk14, by rwa [hqp], by rwa [hqp]⟩

private lemma has7Aux_sound (fuel n : ℕ) (h : has7Aux fuel n = true) :
    ∃ i : ℕ, n / 10 ^ i % 10 = 7 := by
  induction fuel generalizing n with
  | zero => simp [has7Aux] at h
  | succ f ih =>
    unfold has7Aux at h
    split at h
    · simp at h
    · split at h
      · next h7 => exact ⟨0, by simpa using (show n % 10 = 7 from Nat.eq_of_beq_eq_true h7)⟩
      · obtain ⟨i, hi⟩ := ih (n / 10) h
        refine ⟨i + 1, ?_⟩
        rw [pow_succ', ← Nat.div_div_eq_div_mul]
        exact hi

private lemma checkSingleAux_sound (m e : ℕ) (rem k : ℕ)
    (h : checkSingleAux m (10 ^ e) rem (m ^ k) = true) :
    ∃ j, k + 1 ≤ j ∧ j ≤ k + rem ∧ ∃ i, m ^ j / 10 ^ i % 10 = 7 := by
  induction rem generalizing k with
  | zero => simp [checkSingleAux] at h
  | succ r ih =>
    unfold checkSingleAux at h
    dsimp only at h
    have hm_eq : Nat.mul (m ^ k) m = m ^ (k + 1) := by
      change m ^ k * m = m ^ (k + 1)
      rw [← pow_succ]
    rw [hm_eq] at h
    split at h
    · next h7 =>
      obtain ⟨i, hi⟩ := has7Aux_sound _ _ h7
      refine ⟨k + 1, le_rfl, by omega, e + i, ?_⟩
      rw [pow_add 10 e i, ← Nat.div_div_eq_div_mul]
      exact hi
    · obtain ⟨j, hj1, hj2, i, hi⟩ := ih (k + 1) h
      exact ⟨j, by omega, by omega, i, hi⟩

private lemma checkQList_sound (r : ℕ) (qs : List ℕ) (h : checkQList r qs = true) :
    ∀ q ∈ qs, ∃ k, k ≤ 14 ∧ 7 ∈ Nat.digits 10 ((q * 10 ^ 9 + r) ^ k) := by
  induction qs with
  | nil => intro q hq; simp at hq
  | cons hd tl ih =>
    unfold checkQList at h
    simp only [Bool.and_eq_true] at h
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · have h1 : checkSingleAux (q * 10 ^ 9 + r) (10 ^ 9) 13 ((q * 10 ^ 9 + r) ^ 1) = true := by
        simpa [pow_one] using h.1
      obtain ⟨j, _, hj2, i, hi⟩ := checkSingleAux_sound (q * 10 ^ 9 + r) 9 13 1 h1
      exact ⟨j, by omega, OMA.R_oeis_a391205_R1.mem7 i _ hi⟩
    · exact ih h.2 q hq

private def Mask.get (m : Mask) : ℕ → Bool
  | 0 => m.b0
  | 1 => m.b1
  | 2 => m.b2
  | 3 => m.b3
  | 4 => m.b4
  | 5 => m.b5
  | 6 => m.b6
  | 8 => m.b8
  | 9 => m.b9
  | _ => false

private lemma mask_get_update (m : Mask) (c s dig : ℕ) (hdig : dig < 10) (hdig7 : dig ≠ 7) :
    Mask.get {
      b0 := m.b0 || hit c s 0
      b1 := m.b1 || hit c s 1
      b2 := m.b2 || hit c s 2
      b3 := m.b3 || hit c s 3
      b4 := m.b4 || hit c s 4
      b5 := m.b5 || hit c s 5
      b6 := m.b6 || hit c s 6
      b8 := m.b8 || hit c s 8
      b9 := m.b9 || hit c s 9
    } dig = (Mask.get m dig || hit c s dig) := by
  interval_cases dig <;> first | rfl | exact absurd rfl hdig7

private lemma mask_get_empty (dig : ℕ) (hdig : dig < 10) : Mask.get emptyMask dig = false := by
  interval_cases dig <;> rfl

private lemma pow_linear_mod (r q step : ℕ) (h10 : 10 ∣ step) :
    ∀ k : ℕ, (r + q * step) ^ (k + 1) ≡
      r ^ (k + 1) + (k + 1) * r ^ k * q * step [MOD 10 * step] := by
  intro k
  induction k with
  | zero => simp [Nat.ModEq]
  | succ k ih =>
    have hdvd : 10 * step ∣ step * step := by
      obtain ⟨t, ht⟩ := h10
      exact ⟨t, by rw [ht]; ring⟩
    have hmul := ih.mul_right (r + q * step)
    rw [← pow_succ] at hmul
    refine hmul.trans ?_
    have hexp : (r ^ (k + 1) + (k + 1) * r ^ k * q * step) * (r + q * step) =
        (r ^ (k + 2) + (k + 2) * r ^ (k + 1) * q * step) +
          ((k + 1) * r ^ k * q * q) * (step * step) := by
      simp only [pow_succ]; ring
    rw [hexp]
    exact Nat.ModEq.add_left _ (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hdvd _))

private lemma linear_digit_eq {m r step : ℕ} (h10 : 10 ∣ step) (hpos : 0 < step)
    (hmod : m % step = r) (k : ℕ) :
    m ^ (k + 1) / step % 10 =
      (r ^ (k + 1) % (10 * step) / step + (k + 1) * (r ^ k % 10) % 10 * (m / step % 10)) % 10 := by
  have hm : m = r + (m / step) * step := by
    rw [← hmod, mul_comm]
    exact (Nat.mod_add_div m step).symm
  have hlin := pow_linear_mod r (m / step) step h10 k
  rw [← hm] at hlin
  have hdiv : ∀ a b : ℕ, a ≡ b [MOD 10 * step] → a / step % 10 = b / step % 10 := by
    intro a b hab
    change a % (10 * step) = b % (10 * step) at hab
    rw [mul_comm] at hab
    rw [← Nat.mod_mul_right_div_self, hab, Nat.mod_mul_right_div_self]
  rw [hdiv _ _ hlin, Nat.add_mul_div_right _ _ hpos]
  have h1 : r ^ (k + 1) / step % 10 = r ^ (k + 1) % (10 * step) / step % 10 := by
    rw [mul_comm 10 step, Nat.mod_mul_right_div_self, Nat.mod_mod]
  rw [Nat.add_mod, h1]
  have h2 : ((k + 1) * r ^ k * (m / step)) % 10 =
      ((k + 1) * (r ^ k % 10) % 10 * (m / step % 10)) % 10 := by
    simp [Nat.mul_mod]
  rw [h2, ← Nat.add_mod]

private lemma buildMaskAux_sound (r step : ℕ) (dig : ℕ) (hdig : dig < 10) (hdig7 : dig ≠ 7) :
    ∀ rem k (acc : Mask),
      Mask.get (buildMaskAux r step (10 * step) rem k (r ^ k % (10 * step)) acc) dig = true →
      Mask.get acc dig = true ∨
      ∃ j, k + 1 ≤ j ∧ j ≤ k + rem ∧
        (r ^ j % (10 * step) / step + j * (r ^ (j - 1) % 10) % 10 * dig) % 10 = 7 := by
  intro rem
  induction rem with
  | zero =>
    intro k acc h
    exact Or.inl h
  | succ rem ih =>
    intro k acc h
    unfold buildMaskAux at h
    dsimp only at h
    have hm10 : r ^ k % (10 * step) % 10 = r ^ k % 10 :=
      Nat.mod_mod_of_dvd _ (dvd_mul_right 10 step)
    have hnxt : Nat.mod (Nat.mul (r ^ k % (10 * step)) r) (10 * step) = r ^ (k + 1) % (10 * step) := by
      change r ^ k % (10 * step) * r % (10 * step) = r ^ (k + 1) % (10 * step)
      rw [pow_succ, Nat.mod_mul_mod]
    rw [hnxt] at h
    rcases ih (k + 1) _ h with hm' | ⟨j, hj1, hj2, h7⟩
    · rw [mask_get_update _ _ _ dig hdig hdig7, Bool.or_eq_true] at hm'
      rcases hm' with hacc | hhit
      · exact Or.inl hacc
      · unfold hit at hhit
        have h7 : (r ^ (k + 1) % (10 * step) / step + (k + 1) * (r ^ k % (10 * step) % 10) % 10 * dig) % 10 = 7 :=
          Nat.eq_of_beq_eq_true hhit
        rw [hm10] at h7
        refine Or.inr ⟨k + 1, le_rfl, by omega, ?_⟩
        simpa only [Nat.add_sub_cancel] using h7
    · exact Or.inr ⟨j, by omega, by omega, h7⟩

private lemma checkSuffix9_sound :
    ∀ rem d r, 1 ≤ d → d + rem = 9 → r < 10 ^ d →
      checkSuffix9 rem r (10 ^ d) = true →
      ∀ m, 10 ^ d ≤ m → m < 10 ^ 12 → m % 10 ^ d = r →
        (∃ k, k ≤ 14 ∧ 7 ∈ Nat.digits 10 (m ^ k)) ∨
        (10 ^ 9 ≤ m ∧
          ∀ q ∈ Tree.lookup 10 (m % 10 ^ 9 / 10 ^ 6) byMidTree,
            ∃ k, k ≤ 14 ∧ 7 ∈ Nat.digits 10 ((q * 10 ^ 9 + m % 10 ^ 9) ^ k)) := by
  intro rem
  induction rem with
  | zero =>
    intro d r _ hd9 _ hchk m hlo _ hmod
    have hd : d = 9 := by omega
    subst hd
    unfold checkSuffix9 at hchk
    refine Or.inr ⟨hlo, ?_⟩
    rw [hmod]
    exact checkQList_sound r _ hchk
  | succ rem ih =>
    intro d r hd hd9 hr hchk m hlo hhi hmod
    unfold checkSuffix9 at hchk
    dsimp only at hchk
    set step := 10 ^ d
    set mod := Nat.mul 10 step
    have hstep_pos : 0 < step := pow_pos (by decide) d
    have h10 : 10 ∣ step := by
      obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
      exact ⟨10 ^ d', by simp [step, pow_succ']⟩
    generalize hmk : buildMaskAux r step mod 13 1 (Nat.mod r mod) emptyMask = mk at hchk
    rcases mk with ⟨b0, b1, b2, b3, b4, b5, b6, b8, b9⟩
    dsimp only at hchk
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h8⟩, h9⟩ := hchk
    set dig := m / step % 10
    have hdig_lt : dig < 10 := Nat.mod_lt _ (by decide)
    by_cases hdig7 : dig = 7
    · exact Or.inl ⟨1, by decide, by
        rw [pow_one]
        exact OMA.R_oeis_a391205_R1.mem7 d m (by simpa [step, dig] using hdig7)⟩
    have hbranch :
        Mask.get ⟨b0, b1, b2, b3, b4, b5, b6, b8, b9⟩ dig = true ∨
        ((dig ≠ 0 → checkSingleAux (r + dig * step) mod 13 (r + dig * step) = true) ∧
         checkSuffix9 rem (r + dig * step) mod = true) := by
      interval_cases dig
      · simp only [Bool.or_eq_true] at h0
        rcases h0 with hb | hrec
        · exact Or.inl hb
        · exact Or.inr ⟨fun hne => absurd rfl hne, by simpa using hrec⟩
      · simp only [Bool.or_eq_true, Bool.and_eq_true] at h1
        rcases h1 with hb | ⟨hs, hr'⟩
        · exact Or.inl hb
        · exact Or.inr ⟨fun _ => by simpa using hs, by simpa using hr'⟩
      · simp only [Bool.or_eq_true, Bool.and_eq_true] at h2
        rcases h2 with hb | ⟨hs, hr'⟩
        · exact Or.inl hb
        · exact Or.inr ⟨fun _ => by simpa [mul_comm] using hs, by simpa [mul_comm] using hr'⟩
      · simp only [Bool.or_eq_true, Bool.and_eq_true] at h3
        rcases h3 with hb | ⟨hs, hr'⟩
        · exact Or.inl hb
        · exact Or.inr ⟨fun _ => by simpa [mul_comm] using hs, by simpa [mul_comm] using hr'⟩
      · simp only [Bool.or_eq_true, Bool.and_eq_true] at h4
        rcases h4 with hb | ⟨hs, hr'⟩
        · exact Or.inl hb
        · exact Or.inr ⟨fun _ => by simpa [mul_comm] using hs, by simpa [mul_comm] using hr'⟩
      · simp only [Bool.or_eq_true, Bool.and_eq_true] at h5
        rcases h5 with hb | ⟨hs, hr'⟩
        · exact Or.inl hb
        · exact Or.inr ⟨fun _ => by simpa [mul_comm] using hs, by simpa [mul_comm] using hr'⟩
      · simp only [Bool.or_eq_true, Bool.and_eq_true] at h6
        rcases h6 with hb | ⟨hs, hr'⟩
        · exact Or.inl hb
        · exact Or.inr ⟨fun _ => by simpa [mul_comm] using hs, by simpa [mul_comm] using hr'⟩
      · exact absurd rfl hdig7
      · simp only [Bool.or_eq_true, Bool.and_eq_true] at h8
        rcases h8 with hb | ⟨hs, hr'⟩
        · exact Or.inl hb
        · exact Or.inr ⟨fun _ => by simpa [mul_comm] using hs, by simpa [mul_comm] using hr'⟩
      · simp only [Bool.or_eq_true, Bool.and_eq_true] at h9
        rcases h9 with hb | ⟨hs, hr'⟩
        · exact Or.inl hb
        · exact Or.inr ⟨fun _ => by simpa [mul_comm] using hs, by simpa [mul_comm] using hr'⟩
    rcases hbranch with hmask | ⟨hsing, hrec⟩
    · rw [← hmk] at hmask
      have hmask' : Mask.get (buildMaskAux r step (10 * step) 13 1 (r ^ 1 % (10 * step)) emptyMask) dig = true := by
        rw [pow_one]; exact hmask
      rcases buildMaskAux_sound r step dig hdig_lt hdig7 13 1 emptyMask hmask' with hemp | ⟨j, hj1, hj2, h7⟩
      · rw [mask_get_empty dig hdig_lt] at hemp
        simp at hemp
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
        have heq := linear_digit_eq h10 hstep_pos hmod k
        have h7' : m ^ (k + 1) / step % 10 = 7 := by
          rw [heq]
          exact h7
        exact Or.inl ⟨k + 1, by omega, OMA.R_oeis_a391205_R1.mem7 d _ h7'⟩
    · have hmod_eq : mod = 10 ^ (d + 1) := by simp [mod, step, pow_succ']
      have hr2_eq : m % 10 ^ (d + 1) = r + dig * step := by
        have hdiv := Nat.div_add_mod m step
        have hdiv2 := Nat.div_add_mod (m / step) 10
        have hq : m = r + dig * step + (m / step / 10) * (10 * step) := by
          dsimp [dig]; rw [← hmod]; nlinarith
        have hlt : r + dig * step < 10 * step := by
          have : dig ≤ 9 := by omega
          nlinarith
        rw [← hmod_eq]
        change m % (10 * step) = r + dig * step
        rw [hq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
      have hr2_lt : r + dig * step < 10 ^ (d + 1) := by
        rw [← hr2_eq]; exact Nat.mod_lt _ (pow_pos (by decide) _)
      by_cases hm_lt : m < 10 ^ (d + 1)
      · have hdig_ne0 : dig ≠ 0 := by
          intro hdig0
          have hm_eq : m = r := by
            have := Nat.mod_eq_of_lt hm_lt
            rw [hr2_eq, hdig0] at this
            simpa using this.symm
          omega
        have hm_eq : m = r + dig * step := by
          rw [← hr2_eq, Nat.mod_eq_of_lt hm_lt]
        have hsing' : checkSingleAux m (10 ^ (d + 1)) 13 (m ^ 1) = true := by
          simpa [pow_one, hm_eq, ← hmod_eq] using hsing hdig_ne0
        obtain ⟨j, _, hj2, i, hi⟩ := checkSingleAux_sound m (d + 1) 13 1 hsing'
        exact Or.inl ⟨j, by omega, OMA.R_oeis_a391205_R1.mem7 i _ hi⟩
      · have hrec' : checkSuffix9 rem (r + dig * step) (10 ^ (d + 1)) = true := by
          rwa [← hmod_eq]
        exact ih (d + 1) (r + dig * step) (by omega) (by omega) hr2_lt hrec' m (by omega) hhi hr2_eq

-- Kernel-verified computational certificates

set_option maxHeartbeats 4000000 in
private lemma prefix_cert_ok : ps9.ok = true := by
  decide +kernel

private lemma prefix_all_sound (q : ℕ) (hlo : 1000 ≤ q) (hhi : q < 10 ^ 6) :
    (∃ s k i, 0 < k ∧ k ≤ 14 ∧
      (q / 10 ^ s) ^ k / 10 ^ i = ((q / 10 ^ s + 1) ^ k - 1) / 10 ^ i ∧
      (q / 10 ^ s) ^ k / 10 ^ i % 10 = 7) ∨
    q / 1000 ∈ Tree.lookup 10 (q % 1000) byMidTree := by
  have h9 : ps9.ok = true := prefix_cert_ok
  have h8 : ps8.ok = true := checkPreCert_ok_imp 5 9 ps8 h9
  have h7 : ps7.ok = true := checkPreCert_ok_imp 5 8 ps7 h8
  have h6 : ps6.ok = true := checkPreCert_ok_imp 5 7 ps6 h7
  have h5 : ps5.ok = true := checkPreCert_ok_imp 5 6 ps5 h6
  have h4 : ps4.ok = true := checkPreCert_ok_imp 5 5 ps4 h5
  have h3 : ps3.ok = true := checkPreCert_ok_imp 5 4 ps3 h4
  have h2 : ps2.ok = true := checkPreCert_ok_imp 5 3 ps2 h3
  have h1 : ps1.ok = true := checkPreCert_ok_imp 5 2 ps1 h2
  have run : ∀ t, t ≤ 5 → 1 ≤ q / 10 ^ t → q / 10 ^ t ≤ 9 →
      (∃ s k i, 0 < k ∧ k ≤ 14 ∧
        (q / 10 ^ s) ^ k / 10 ^ i = ((q / 10 ^ s + 1) ^ k - 1) / 10 ^ i ∧
        (q / 10 ^ s) ^ k / 10 ^ i % 10 = 7) ∨
      q / 1000 ∈ Tree.lookup 10 (q % 1000) byMidTree := by
    intro t ht h1' h9'
    set d := q / 10 ^ t with hd
    interval_cases d
    · exact checkPreCert_sound 5 1 ps0 h1 q t ht hlo hd.symm
    · exact checkPreCert_sound 5 2 ps1 h2 q t ht hlo hd.symm
    · exact checkPreCert_sound 5 3 ps2 h3 q t ht hlo hd.symm
    · exact checkPreCert_sound 5 4 ps3 h4 q t ht hlo hd.symm
    · exact checkPreCert_sound 5 5 ps4 h5 q t ht hlo hd.symm
    · exact checkPreCert_sound 5 6 ps5 h6 q t ht hlo hd.symm
    · exact checkPreCert_sound 5 7 ps6 h7 q t ht hlo hd.symm
    · exact checkPreCert_sound 5 8 ps7 h8 q t ht hlo hd.symm
    · exact checkPreCert_sound 5 9 ps8 h9 q t ht hlo hd.symm
  by_cases h4' : q < 10 ^ 4
  · exact run 3 (by decide) (by omega) (by omega)
  · by_cases h5' : q < 10 ^ 5
    · exact run 4 (by decide) (by omega) (by omega)
    · exact run 5 (by decide) (by omega) (by omega)

private lemma small_ok :
    ∀ m : Fin 100, 3 ≤ m.val → m.val % 2 = 1 → m.val % 10 ≠ 5 →
      checkSingleAux m.val 1 14 1 = true := by
  decide +kernel

private lemma mod100_screen :
    ∀ r : Fin 100, r.val % 2 = 1 → r.val % 10 ≠ 5 →
      r.val ∉ ([1, 21, 41, 51, 61, 81, 9, 29, 49, 69, 89, 99] : List ℕ) →
      ∃ k : Fin 15, ∃ i : Fin 2, r.val ^ k.val / 10 ^ i.val % 10 = 7 := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private lemma suffix_1 : checkSuffix9 7 1 (10 ^ 2) = true := by decide +kernel
set_option maxHeartbeats 2000000 in
private lemma suffix_21 : checkSuffix9 7 21 (10 ^ 2) = true := by decide +kernel
set_option maxHeartbeats 2000000 in
private lemma suffix_41 : checkSuffix9 7 41 (10 ^ 2) = true := by decide +kernel
set_option maxHeartbeats 2000000 in
private lemma suffix_51 : checkSuffix9 7 51 (10 ^ 2) = true := by decide +kernel
set_option maxHeartbeats 2000000 in
private lemma suffix_61 : checkSuffix9 7 61 (10 ^ 2) = true := by decide +kernel
set_option maxHeartbeats 2000000 in
private lemma suffix_81 : checkSuffix9 7 81 (10 ^ 2) = true := by decide +kernel
set_option maxHeartbeats 2000000 in
private lemma suffix_9 : checkSuffix9 7 9 (10 ^ 2) = true := by decide +kernel
set_option maxHeartbeats 2000000 in
private lemma suffix_29 : checkSuffix9 7 29 (10 ^ 2) = true := by decide +kernel
set_option maxHeartbeats 2000000 in
private lemma suffix_49 : checkSuffix9 7 49 (10 ^ 2) = true := by decide +kernel
set_option maxHeartbeats 2000000 in
private lemma suffix_69 : checkSuffix9 7 69 (10 ^ 2) = true := by decide +kernel
set_option maxHeartbeats 2000000 in
private lemma suffix_89 : checkSuffix9 7 89 (10 ^ 2) = true := by decide +kernel
set_option maxHeartbeats 2000000 in
private lemma suffix_99 : checkSuffix9 7 99 (10 ^ 2) = true := by decide +kernel

private theorem solve_H1 : OMA.R_oeis_a391205_R1_H1_R3_H1_R1.H1 := by
  intro m hm3 hm12 hodd h5
  by_cases h100 : m < 100
  · have hchk := small_ok ⟨m, h100⟩ hm3 hodd h5
    have hchk' : checkSingleAux m (10 ^ 0) 14 (m ^ 0) = true := by simpa using hchk
    obtain ⟨j, _, hj2, i, hi⟩ := checkSingleAux_sound m 0 14 0 hchk'
    exact ⟨j, by omega, OMA.R_oeis_a391205_R1.mem7 i _ hi⟩
  · set r0 := m % 100
    have hr0_lt : r0 < 100 := Nat.mod_lt m (by decide)
    have hr0_odd : r0 % 2 = 1 := by omega
    have hr0_5 : r0 % 10 ≠ 5 := by omega
    by_cases hmem : r0 ∈ ([1, 21, 41, 51, 61, 81, 9, 29, 49, 69, 89, 99] : List ℕ)
    · have hsuf : checkSuffix9 7 r0 (10 ^ 2) = true := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h
        · rw [h]; exact suffix_1
        · rw [h]; exact suffix_21
        · rw [h]; exact suffix_41
        · rw [h]; exact suffix_51
        · rw [h]; exact suffix_61
        · rw [h]; exact suffix_81
        · rw [h]; exact suffix_9
        · rw [h]; exact suffix_29
        · rw [h]; exact suffix_49
        · rw [h]; exact suffix_69
        · rw [h]; exact suffix_89
        · rw [h]; exact suffix_99
      rcases checkSuffix9_sound 7 2 r0 (by decide) (by decide) hr0_lt hsuf m (by omega) hm12 rfl with
        hdone | ⟨hge9, hqs⟩
      · exact hdone
      · set p := m / 10 ^ 6
        have hp_lo : 1000 ≤ p := by omega
        have hp_hi : p < 10 ^ 6 := by omega
        rcases prefix_all_sound p hp_lo hp_hi with ⟨s, k, i, hk0, hk14, hsame, hsev⟩ | hmid
        · have hdiv : p / 10 ^ s = m / 10 ^ (6 + s) := by
            change m / 10 ^ 6 / 10 ^ s = m / 10 ^ (6 + s)
            rw [pow_add, ← Nat.div_div_eq_div_mul]
          rw [hdiv] at hsame hsev
          have h7 := OMA.R_oeis_a391205_R1_H1_R3_H1_R1.common_quotient hk0 hsame hsev
          exact ⟨k, hk14, OMA.R_oeis_a391205_R1.mem7 ((6 + s) * k + i) _ h7⟩
        · have hmod_eq : p % 1000 = m % 10 ^ 9 / 10 ^ 6 := by omega
          have hq_eq : p / 1000 = m / 10 ^ 9 := by omega
          rw [hmod_eq, hq_eq] at hmid
          have hrec_eq : m / 10 ^ 9 * 10 ^ 9 + m % 10 ^ 9 = m := by omega
          have hq := hqs (m / 10 ^ 9) hmid
          rw [hrec_eq] at hq
          exact hq
    · obtain ⟨⟨k, hk⟩, ⟨i, hi⟩, h7⟩ := mod100_screen ⟨r0, hr0_lt⟩ hr0_odd hr0_5 hmem
      have hmk : r0 ^ k % 100 = m ^ k % 100 := (Nat.mod_modEq m 100).pow k
      have hm7 : m ^ k / 10 ^ i % 10 = 7 := by
        interval_cases i <;> simp only [pow_zero, pow_one, Nat.div_one] at h7 ⊢ <;> omega
      exact ⟨k, by omega, OMA.R_oeis_a391205_R1.mem7 i _ hm7⟩

end OMA.Proof_oeis_a391205_R1_H1_R3_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a391205_R1_H1_R3_H1_R1.H1 :=
  OMA.Proof_oeis_a391205_R1_H1_R3_H1_R1_H1.solve_H1
