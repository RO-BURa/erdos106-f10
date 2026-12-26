/- All 126 orders of the left ends. -/
import F10.Chain.C0
import F10.Chain.C1
import F10.Chain.C2
import F10.Chain.C3
import F10.Chain.C4
import F10.Chain.C5
import F10.Chain.C6
import F10.Chain.C7
namespace F10.Chain

macro "assumption_orders" : tactic => `(tactic| first
  | exact c0000
  | exact c0001
  | exact c0002
  | exact c0003
  | exact c0004
  | exact c0005
  | exact c0011
  | exact c0012
  | exact c0013
  | exact c0014
  | exact c0015
  | exact c0022
  | exact c0023
  | exact c0024
  | exact c0025
  | exact c0033
  | exact c0034
  | exact c0035
  | exact c0044
  | exact c0045
  | exact c0055
  | exact c0111
  | exact c0112
  | exact c0113
  | exact c0114
  | exact c0115
  | exact c0122
  | exact c0123
  | exact c0124
  | exact c0125
  | exact c0133
  | exact c0134
  | exact c0135
  | exact c0144
  | exact c0145
  | exact c0155
  | exact c0222
  | exact c0223
  | exact c0224
  | exact c0225
  | exact c0233
  | exact c0234
  | exact c0235
  | exact c0244
  | exact c0245
  | exact c0255
  | exact c0333
  | exact c0334
  | exact c0335
  | exact c0344
  | exact c0345
  | exact c0355
  | exact c0444
  | exact c0445
  | exact c0455
  | exact c0555
  | exact c1111
  | exact c1112
  | exact c1113
  | exact c1114
  | exact c1115
  | exact c1122
  | exact c1123
  | exact c1124
  | exact c1125
  | exact c1133
  | exact c1134
  | exact c1135
  | exact c1144
  | exact c1145
  | exact c1155
  | exact c1222
  | exact c1223
  | exact c1224
  | exact c1225
  | exact c1233
  | exact c1234
  | exact c1235
  | exact c1244
  | exact c1245
  | exact c1255
  | exact c1333
  | exact c1334
  | exact c1335
  | exact c1344
  | exact c1345
  | exact c1355
  | exact c1444
  | exact c1445
  | exact c1455
  | exact c1555
  | exact c2222
  | exact c2223
  | exact c2224
  | exact c2225
  | exact c2233
  | exact c2234
  | exact c2235
  | exact c2244
  | exact c2245
  | exact c2255
  | exact c2333
  | exact c2334
  | exact c2335
  | exact c2344
  | exact c2345
  | exact c2355
  | exact c2444
  | exact c2445
  | exact c2455
  | exact c2555
  | exact c3333
  | exact c3334
  | exact c3335
  | exact c3344
  | exact c3345
  | exact c3355
  | exact c3444
  | exact c3445
  | exact c3455
  | exact c3555
  | exact c4444
  | exact c4445
  | exact c4455
  | exact c4555
  | exact c5555)

theorem all (r0 r1 r2 r3 : ℕ) (h1 : r0 ≤ r1) (h2 : r1 ≤ r2) (h3 : r2 ≤ r3) (h4 : r3 ≤ 5) : ∃ t, check [r0, r1, r2, r3] t [] [] = true := by
  have a3 : r2 ≤ 5 := by omega
  have a2 : r1 ≤ 5 := by omega
  have a1 : r0 ≤ 5 := by omega
  interval_cases r0 <;> interval_cases r1 <;> first
    | (exfalso; omega)
    | (interval_cases r2 <;> first
        | (exfalso; omega)
        | (interval_cases r3 <;> first | (exfalso; omega) | assumption_orders))
end F10.Chain
