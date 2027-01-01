import LPPart

/-!
Exact integer Farkas certificates for quaternary Hermitian-rank-split
LP exclusions, generated from the independently verified sweep data.
Each theorem `cell_n_k_d<d>` is kernel-checked by `decide +kernel`:
every case certificate satisfies `certOK` (dual feasibility with
strictly negative objective) and the cases cover every Hermitian
rank `h` in `[k - n/2, k]`.  The corollary `noCode_n_k_d<d>` applies
`cellOK_semantic`: no weight distribution of a linear `[n,k,>=d]_4`
code of any Hermitian rank in range can exist.
-/

set_option maxHeartbeats 0

/-! Cell [98,16]_4: live d_UB = 61, certified d_UB <= 60 (N1 unconditional). -/
def case_98_16_d61_0 : LP := {
  n := 98, M := 4294967296, xs := fullXs 98 61,
  slo := 1879048191, shi := 2684354559,
  js := [(1, 16744456440), (2, 4090404208), (3, 924894501), (4, 174375459), (5, 30476352), (6, 4321530), (7, 548793), (8, 47691), (9, 3402)],
  Y := -44672057292, P := 5793948160, Q := 0 }

def case_98_16_d61_1 : LP := {
  n := 98, M := 4294967296, xs := evenXs 98 61,
  slo := 4294967295, shi := 4294967295,
  js := [(1, 31138336), (2, 6233104), (3, 1406152), (4, 231733), (5, 36748), (6, 4134), (7, 420), (8, 21)],
  Y := -33306868, P := 0, Q := 0 }

def case_98_16_d61_2 : LP := {
  n := 98, M := 4294967296, xs := fullXs 98 61,
  slo := 1073741823, shi := 1073741823,
  js := [(1, 64862637060), (2, 15917657360), (3, 3593461650), (4, 678511605), (5, 118381437), (6, 16789158), (7, 2124360), (8, 184653), (9, 13041)],
  Y := -174181212180, P := 28969740800, Q := 0 }

def cases_98_16_d61 : List LP := [case_98_16_d61_0, case_98_16_d61_1, case_98_16_d61_2]

theorem cell_98_16_d61 : cellOK 98 16 61 cases_98_16_d61 = true := by
  decide +kernel

theorem noCode_98_16_d61 : ∀ h, 16 - 98 / 2 ≤ h → h ≤ 16 → ∀ A, ¬ DelsarteH 98 16 61 h A :=
  cellOK_semantic 98 16 61 cases_98_16_d61 cell_98_16_d61

/-! Cell [116,7]_4: live d_UB = 83, certified d_UB <= 82 (N0 (already known in prior art)). -/
def case_116_7_d83_0 : LP := {
  n := 116, M := 16384, xs := fullXs 116 83,
  slo := 7167, shi := 10239,
  js := [(1, 765), (2, 64), (3, 5)],
  Y := -2696, P := 0, Q := 528 }

def case_116_7_d83_1 : LP := {
  n := 116, M := 16384, xs := evenXs 116 83,
  slo := 16383, shi := 16383,
  js := [(1, 183), (2, 14), (3, 1)],
  Y := -1084, P := 0, Q := 0 }

def case_116_7_d83_2 : LP := {
  n := 116, M := 16384, xs := fullXs 116 83,
  slo := 4095, shi := 4095,
  js := [(1, 139), (2, 10), (3, 1)],
  Y := -484, P := 96, Q := 0 }

def cases_116_7_d83 : List LP := [case_116_7_d83_0, case_116_7_d83_1, case_116_7_d83_2]

theorem cell_116_7_d83 : cellOK 116 7 83 cases_116_7_d83 = true := by
  decide +kernel

theorem noCode_116_7_d83 : ∀ h, 7 - 116 / 2 ≤ h → h ≤ 7 → ∀ A, ¬ DelsarteH 116 7 83 h A :=
  cellOK_semantic 116 7 83 cases_116_7_d83 cell_116_7_d83

/-! Cell [143,13]_4: live d_UB = 97, certified d_UB <= 96 (N1 unconditional). -/
def case_143_13_d97_0 : LP := {
  n := 143, M := 67108864, xs := fullXs 143 97,
  slo := 29360127, shi := 41943039,
  js := [(1, 1184758753115), (2, 168204626471), (3, 23403442447), (4, 2361905413), (5, 204307885), (6, 12108105), (7, 331905)],
  Y := -4350381700259, P := 437147311104, Q := 0 }

def case_143_13_d97_1 : LP := {
  n := 143, M := 67108864, xs := evenXs 143 97,
  slo := 67108863, shi := 67108863,
  js := [(1, 50985), (2, 6018), (3, 830), (4, 59), (5, 5)],
  Y := -73431, P := 0, Q := 0 }

def case_143_13_d97_2 : LP := {
  n := 143, M := 67108864, xs := fullXs 143 97,
  slo := 16777215, shi := 16777215,
  js := [(1, 1982070703599), (2, 274471244803), (3, 38889781203), (4, 3854228409), (5, 336063545), (6, 19476525), (7, 502845)],
  Y := -6849632888847, P := 807482317824, Q := 0 }

def cases_143_13_d97 : List LP := [case_143_13_d97_0, case_143_13_d97_1, case_143_13_d97_2]

theorem cell_143_13_d97 : cellOK 143 13 97 cases_143_13_d97 = true := by
  decide +kernel

theorem noCode_143_13_d97 : ∀ h, 13 - 143 / 2 ≤ h → h ≤ 13 → ∀ A, ¬ DelsarteH 143 13 97 h A :=
  cellOK_semantic 143 13 97 cases_143_13_d97 cell_143_13_d97

/-! Cell [148,7]_4: live d_UB = 107, certified d_UB <= 106 (N1 unconditional). -/
def case_148_7_d107_0 : LP := {
  n := 148, M := 16384, xs := fullXs 148 107,
  slo := 7167, shi := 10239,
  js := [(1, 231), (2, 14), (3, 1)],
  Y := -1692, P := 0, Q := 1056 }

def case_148_7_d107_1 : LP := {
  n := 148, M := 16384, xs := evenXs 148 107,
  slo := 16383, shi := 16383,
  js := [(1, 837), (2, 58), (3, 3)],
  Y := -5940, P := 0, Q := 0 }

def case_148_7_d107_2 : LP := {
  n := 148, M := 16384, xs := fullXs 148 107,
  slo := 4095, shi := 4095,
  js := [(1, 641), (2, 46), (3, 3)],
  Y := -3180, P := 352, Q := 0 }

def cases_148_7_d107 : List LP := [case_148_7_d107_0, case_148_7_d107_1, case_148_7_d107_2]

theorem cell_148_7_d107 : cellOK 148 7 107 cases_148_7_d107 = true := by
  decide +kernel

theorem noCode_148_7_d107 : ∀ h, 7 - 148 / 2 ≤ h → h ≤ 7 → ∀ A, ¬ DelsarteH 148 7 107 h A :=
  cellOK_semantic 148 7 107 cases_148_7_d107 cell_148_7_d107

/-! Cell [149,18]_4: live d_UB = 96, certified d_UB <= 95 (N1 unconditional). -/
def case_149_18_d96_0 : LP := {
  n := 149, M := 68719476736, xs := fullXs 149 96,
  slo := 30064771071, shi := 42949672959,
  js := [(1, 1126463742), (2, 212662572), (3, 43164972), (4, 6440292), (5, 982692), (6, 109881), (7, 12537), (8, 847), (9, 63)],
  Y := -2196379422, P := 0, Q := 0 }

def case_149_18_d96_1 : LP := {
  n := 149, M := 68719476736, xs := evenXs 149 96,
  slo := 68719476735, shi := 68719476735,
  js := [(1, 387749082), (2, 76836564), (3, 15212532), (4, 2338524), (5, 347772), (6, 39603), (7, 4347), (8, 301), (9, 21)],
  Y := -846726090, P := 0, Q := 0 }

def case_149_18_d96_2 : LP := {
  n := 149, M := 68719476736, xs := fullXs 149 96,
  slo := 17179869183, shi := 17179869183,
  js := [(1, 970386423458), (2, 183984721068), (3, 37409749908), (4, 5570326228), (5, 849301324), (6, 95003269), (7, 10836539), (8, 730079), (9, 54089)],
  Y := -2051762601198, P := 276723399680, Q := 0 }

def cases_149_18_d96 : List LP := [case_149_18_d96_0, case_149_18_d96_1, case_149_18_d96_2]

theorem cell_149_18_d96 : cellOK 149 18 96 cases_149_18_d96 = true := by
  decide +kernel

theorem noCode_149_18_d96 : ∀ h, 18 - 149 / 2 ≤ h → h ≤ 18 → ∀ A, ¬ DelsarteH 149 18 96 h A :=
  cellOK_semantic 149 18 96 cases_149_18_d96 cell_149_18_d96

/-! Cell [152,7]_4: live d_UB = 110, certified d_UB <= 109 (N1 unconditional). -/
def case_152_7_d110_0 : LP := {
  n := 152, M := 16384, xs := fullXs 152 110,
  slo := 7167, shi := 10239,
  js := [(1, 1035), (2, 64), (3, 5)],
  Y := -5792, P := 528, Q := 0 }

def case_152_7_d110_1 : LP := {
  n := 152, M := 16384, xs := evenXs 152 110,
  slo := 16383, shi := 16383,
  js := [(1, 659), (2, 46), (3, 3)],
  Y := -3432, P := 0, Q := 0 }

def case_152_7_d110_2 : LP := {
  n := 152, M := 16384, xs := fullXs 152 110,
  slo := 4095, shi := 4095,
  js := [(1, 855), (2, 58), (3, 3)],
  Y := -6264, P := 4576, Q := 0 }

def cases_152_7_d110 : List LP := [case_152_7_d110_0, case_152_7_d110_1, case_152_7_d110_2]

theorem cell_152_7_d110 : cellOK 152 7 110 cases_152_7_d110 = true := by
  decide +kernel

theorem noCode_152_7_d110 : ∀ h, 7 - 152 / 2 ≤ h → h ≤ 7 → ∀ A, ¬ DelsarteH 152 7 110 h A :=
  cellOK_semantic 152 7 110 cases_152_7_d110 cell_152_7_d110

/-! Cell [153,7]_4: live d_UB = 111, certified d_UB <= 110 (N1 unconditional). -/
def case_153_7_d111_0 : LP := {
  n := 153, M := 16384, xs := fullXs 153 111,
  slo := 7167, shi := 10239,
  js := [(1, 748), (2, 53), (3, 3)],
  Y := -4068, P := 0, Q := 0 }

def case_153_7_d111_1 : LP := {
  n := 153, M := 16384, xs := evenXs 153 111,
  slo := 16383, shi := 16383,
  js := [(1, 1140), (2, 77), (3, 3)],
  Y := -7596, P := 0, Q := 0 }

def case_153_7_d111_2 : LP := {
  n := 153, M := 16384, xs := fullXs 153 111,
  slo := 4095, shi := 4095,
  js := [(1, 748), (2, 53), (3, 3)],
  Y := -4068, P := 0, Q := 0 }

def cases_153_7_d111 : List LP := [case_153_7_d111_0, case_153_7_d111_1, case_153_7_d111_2]

theorem cell_153_7_d111 : cellOK 153 7 111 cases_153_7_d111 = true := by
  decide +kernel

theorem noCode_153_7_d111 : ∀ h, 7 - 153 / 2 ≤ h → h ≤ 7 → ∀ A, ¬ DelsarteH 153 7 111 h A :=
  cellOK_semantic 153 7 111 cases_153_7_d111 cell_153_7_d111

/-! Cell [161,17]_4: live d_UB = 106, certified d_UB <= 105 (N1 unconditional). -/
def case_161_17_d106_0 : LP := {
  n := 161, M := 17179869184, xs := fullXs 161 106,
  slo := 7516192767, shi := 10737418239,
  js := [(1, 237247048273704), (2, 42752163873575), (3, 6926607244990), (4, 958484381967), (5, 117238008610), (6, 12092888261), (7, 1016375010), (8, 63846741), (9, 2317182)],
  Y := -838520548313916, P := 0, Q := 55952157381120 }

def case_161_17_d106_1 : LP := {
  n := 161, M := 17179869184, xs := evenXs 161 106,
  slo := 17179869183, shi := 17179869183,
  js := [(1, 7692083252), (2, 1361760065), (3, 226249341), (4, 30837177), (5, 3786189), (6, 382819), (7, 31591), (8, 1939), (9, 63)],
  Y := -25623564452, P := 0, Q := 0 }

def case_161_17_d106_2 : LP := {
  n := 161, M := 17179869184, xs := fullXs 161 106,
  slo := 4294967295, shi := 4294967295,
  js := [(1, 23864839997312), (2, 4266293945175), (3, 694460791684), (4, 95836671927), (5, 11756475448), (6, 1215527429), (7, 102411988), (8, 6488573), (9, 239568)],
  Y := -85520716217244, P := 0, Q := 5086559761920 }

def cases_161_17_d106 : List LP := [case_161_17_d106_0, case_161_17_d106_1, case_161_17_d106_2]

theorem cell_161_17_d106 : cellOK 161 17 106 cases_161_17_d106 = true := by
  decide +kernel

theorem noCode_161_17_d106 : ∀ h, 17 - 161 / 2 ≤ h → h ≤ 17 → ∀ A, ¬ DelsarteH 161 17 106 h A :=
  cellOK_semantic 161 17 106 cases_161_17_d106 cell_161_17_d106

/-! Cell [163,15]_4: live d_UB = 109, certified d_UB <= 108 (N1 unconditional). -/
def case_163_15_d109_0 : LP := {
  n := 163, M := 1073741824, xs := fullXs 163 109,
  slo := 469762047, shi := 671088639,
  js := [(1, 81392472), (2, 11173512), (3, 1951528), (4, 196217), (5, 24117), (6, 1435), (7, 119)],
  Y := -177888312, P := 27417600, Q := 0 }

def case_163_15_d109_1 : LP := {
  n := 163, M := 1073741824, xs := evenXs 163 109,
  slo := 1073741823, shi := 1073741823,
  js := [(1, 42475608), (2, 6277320), (3, 870888), (4, 94925), (5, 9225), (6, 615), (7, 35)],
  Y := -174703032, P := 0, Q := 0 }

def case_163_15_d109_2 : LP := {
  n := 163, M := 1073741824, xs := fullXs 163 109,
  slo := 268435455, shi := 268435455,
  js := [(1, 47522160), (2, 6282024), (3, 1109168), (4, 109741), (5, 13830), (6, 815), (7, 70)],
  Y := -111559896, P := 34272000, Q := 0 }

def cases_163_15_d109 : List LP := [case_163_15_d109_0, case_163_15_d109_1, case_163_15_d109_2]

theorem cell_163_15_d109 : cellOK 163 15 109 cases_163_15_d109 = true := by
  decide +kernel

theorem noCode_163_15_d109 : ∀ h, 15 - 163 / 2 ≤ h → h ≤ 15 → ∀ A, ¬ DelsarteH 163 15 109 h A :=
  cellOK_semantic 163 15 109 cases_163_15_d109 cell_163_15_d109

/-! Cell [164,10]_4: live d_UB = 116, certified d_UB <= 115 (N1 unconditional). -/
def case_164_10_d116_0 : LP := {
  n := 164, M := 1048576, xs := fullXs 164 116,
  slo := 458751, shi := 655359,
  js := [(1, 383784), (2, 38184), (3, 3264), (4, 184), (5, 5)],
  Y := -1801944, P := 0, Q := 0 }

def case_164_10_d116_1 : LP := {
  n := 164, M := 1048576, xs := evenXs 164 116,
  slo := 1048575, shi := 1048575,
  js := [(1, 1303348), (2, 131648), (3, 11172), (4, 600), (5, 15)],
  Y := -5772072, P := 0, Q := 0 }

def case_164_10_d116_2 : LP := {
  n := 164, M := 1048576, xs := fullXs 164 116,
  slo := 262143, shi := 262143,
  js := [(1, 529584), (2, 45460), (3, 3792), (4, 204), (5, 5)],
  Y := -3254652, P := 3797376, Q := 0 }

def cases_164_10_d116 : List LP := [case_164_10_d116_0, case_164_10_d116_1, case_164_10_d116_2]

theorem cell_164_10_d116 : cellOK 164 10 116 cases_164_10_d116 = true := by
  decide +kernel

theorem noCode_164_10_d116 : ∀ h, 10 - 164 / 2 ≤ h → h ≤ 10 → ∀ A, ¬ DelsarteH 164 10 116 h A :=
  cellOK_semantic 164 10 116 cases_164_10_d116 cell_164_10_d116

/-! Cell [165,20]_4: live d_UB = 106, certified d_UB <= 105 (N1 unconditional). -/
def case_165_20_d106_0 : LP := {
  n := 165, M := 1099511627776, xs := fullXs 165 106,
  slo := 687194767359, shi := 687194767359,
  js := [(1, 3805855213638752727688), (2, 765043222601195457476), (3, 147743469409571598924), (4, 23762202419398494832), (5, 3594177079806817040), (6, 465214945288112571), (7, 54325041434015737), (8, 5224654332902438), (9, 410963941263834), (10, 23461996030935), (11, 663952330965)],
  Y := -10819334097834999243000, P := 0, Q := 730825491281705164800 }

def case_165_20_d106_1 : LP := {
  n := 165, M := 1099511627776, xs := fullXs 165 106,
  slo := 481036337151, shi := 584115552255,
  js := [(1, 18307552075458579736), (2, 3649042726256700092), (3, 696537832181174268), (4, 112233194303021104), (5, 16983517707124400), (6, 2204554653811737), (7, 258021461126569), (8, 24964151377326), (9, 1977874878798), (10, 113183705985), (11, 3196701585)],
  Y := -53743991577495657240, P := 5621734548320808960, Q := 0 }

def case_165_20_d106_2 : LP := {
  n := 165, M := 1099511627776, xs := evenXs 165 106,
  slo := 1099511627775, shi := 1099511627775,
  js := [(1, 34037471512), (2, 6507085132), (3, 1410431248), (4, 210710656), (5, 33608176), (6, 3945943), (7, 465346), (8, 38248), (9, 2814), (10, 105)],
  Y := -36382566880, P := 0, Q := 0 }

def case_165_20_d106_3 : LP := {
  n := 165, M := 1099511627776, xs := fullXs 165 106,
  slo := 274877906943, shi := 274877906943,
  js := [(1, 73398508943451881080), (2, 14468993308188602924), (3, 2782709692219245588), (4, 445662177863710288), (5, 67733405135739632), (6, 8743361844693897), (7, 1025940080892127), (8, 98595393658514), (9, 7807028623974), (10, 441409762221), (11, 11987778099)],
  Y := -208228696270858495848, P := 25940025959681433600, Q := 0 }

def cases_165_20_d106 : List LP := [case_165_20_d106_0, case_165_20_d106_1, case_165_20_d106_2, case_165_20_d106_3]

theorem cell_165_20_d106 : cellOK 165 20 106 cases_165_20_d106 = true := by
  decide +kernel

theorem noCode_165_20_d106 : ∀ h, 20 - 165 / 2 ≤ h → h ≤ 20 → ∀ A, ¬ DelsarteH 165 20 106 h A :=
  cellOK_semantic 165 20 106 cases_165_20_d106 cell_165_20_d106

/-! Cell [172,10]_4: live d_UB = 122, certified d_UB <= 121 (N1 unconditional). -/
def case_172_10_d122_0 : LP := {
  n := 172, M := 1048576, xs := fullXs 172 122,
  slo := 458751, shi := 655359,
  js := [(1, 543058), (2, 53240), (3, 4300), (4, 216), (5, 5)],
  Y := -2399016, P := 0, Q := 0 }

def case_172_10_d122_1 : LP := {
  n := 172, M := 1048576, xs := evenXs 172 122,
  slo := 1048575, shi := 1048575,
  js := [(1, 602694), (2, 55344), (3, 4680), (4, 232), (5, 5)],
  Y := -2566344, P := 0, Q := 0 }

def case_172_10_d122_2 : LP := {
  n := 172, M := 1048576, xs := fullXs 172 122,
  slo := 262143, shi := 262143,
  js := [(1, 843738), (2, 75012), (3, 5628), (4, 252), (5, 5)],
  Y := -5218164, P := 7047040, Q := 0 }

def cases_172_10_d122 : List LP := [case_172_10_d122_0, case_172_10_d122_1, case_172_10_d122_2]

theorem cell_172_10_d122 : cellOK 172 10 122 cases_172_10_d122 = true := by
  decide +kernel

theorem noCode_172_10_d122 : ∀ h, 10 - 172 / 2 ≤ h → h ≤ 10 → ∀ A, ¬ DelsarteH 172 10 122 h A :=
  cellOK_semantic 172 10 122 cases_172_10_d122 cell_172_10_d122

/-! Cell [178,8]_4: live d_UB = 128, certified d_UB <= 127 (N1 unconditional). -/
def case_178_8_d128_0 : LP := {
  n := 178, M := 65536, xs := fullXs 178 128,
  slo := 28671, shi := 40959,
  js := [(1, 1791), (2, 109), (3, 9)],
  Y := -4449, P := 1144, Q := 0 }

def case_178_8_d128_1 : LP := {
  n := 178, M := 65536, xs := evenXs 178 128,
  slo := 65535, shi := 65535,
  js := [(1, 572), (2, 28), (3, 3)],
  Y := -1260, P := 0, Q := 0 }

def case_178_8_d128_2 : LP := {
  n := 178, M := 65536, xs := fullXs 178 128,
  slo := 16383, shi := 16383,
  js := [(1, 696), (2, 40), (3, 3)],
  Y := -3672, P := 4576, Q := 0 }

def cases_178_8_d128 : List LP := [case_178_8_d128_0, case_178_8_d128_1, case_178_8_d128_2]

theorem cell_178_8_d128 : cellOK 178 8 128 cases_178_8_d128 = true := by
  decide +kernel

theorem noCode_178_8_d128 : ∀ h, 8 - 178 / 2 ≤ h → h ≤ 8 → ∀ A, ¬ DelsarteH 178 8 128 h A :=
  cellOK_semantic 178 8 128 cases_178_8_d128 cell_178_8_d128

/-! Cell [179,9]_4: live d_UB = 128, certified d_UB <= 127 (N1 unconditional). -/
def case_179_9_d128_0 : LP := {
  n := 179, M := 262144, xs := fullXs 179 128,
  slo := 114687, shi := 163839,
  js := [(1, 420366), (2, 29794), (3, 2494), (4, 47)],
  Y := -1007054, P := 233376, Q := 0 }

def case_179_9_d128_1 : LP := {
  n := 179, M := 262144, xs := evenXs 179 128,
  slo := 262143, shi := 262143,
  js := [(1, 8418), (2, 502), (3, 50), (4, 1)],
  Y := -18890, P := 0, Q := 0 }

def case_179_9_d128_2 : LP := {
  n := 179, M := 262144, xs := fullXs 179 128,
  slo := 65535, shi := 65535,
  js := [(1, 10630), (2, 706), (3, 54), (4, 1)],
  Y := -54774, P := 77792, Q := 0 }

def cases_179_9_d128 : List LP := [case_179_9_d128_0, case_179_9_d128_1, case_179_9_d128_2]

theorem cell_179_9_d128 : cellOK 179 9 128 cases_179_9_d128 = true := by
  decide +kernel

theorem noCode_179_9_d128 : ∀ h, 9 - 179 / 2 ≤ h → h ≤ 9 → ∀ A, ¬ DelsarteH 179 9 128 h A :=
  cellOK_semantic 179 9 128 cases_179_9_d128 cell_179_9_d128

/-! Cell [191,10]_4: live d_UB = 136, certified d_UB <= 135 (N1 unconditional). -/
def case_191_10_d136_0 : LP := {
  n := 191, M := 1048576, xs := fullXs 191 136,
  slo := 458751, shi := 655359,
  js := [(1, 107430869), (2, 9483502), (3, 736710), (4, 33081), (5, 645)],
  Y := -489538329, P := 36836800, Q := 0 }

def case_191_10_d136_1 : LP := {
  n := 191, M := 1048576, xs := evenXs 191 136,
  slo := 1048575, shi := 1048575,
  js := [(1, 2261375), (2, 185966), (3, 15234), (4, 729), (5, 15)],
  Y := -10556585, P := 0, Q := 0 }

def case_191_10_d136_2 : LP := {
  n := 191, M := 1048576, xs := fullXs 191 136,
  slo := 262143, shi := 262143,
  js := [(1, 4079743), (2, 313814), (3, 23682), (4, 933), (5, 15)],
  Y := -24299445, P := 32269952, Q := 0 }

def cases_191_10_d136 : List LP := [case_191_10_d136_0, case_191_10_d136_1, case_191_10_d136_2]

theorem cell_191_10_d136 : cellOK 191 10 136 cases_191_10_d136 = true := by
  decide +kernel

theorem noCode_191_10_d136 : ∀ h, 10 - 191 / 2 ≤ h → h ≤ 10 → ∀ A, ¬ DelsarteH 191 10 136 h A :=
  cellOK_semantic 191 10 136 cases_191_10_d136 cell_191_10_d136

/-! Cell [191,11]_4: live d_UB = 134, certified d_UB <= 133 (N1 unconditional). -/
def case_191_11_d134_0 : LP := {
  n := 191, M := 4194304, xs := fullXs 191 134,
  slo := 1835007, shi := 2621439,
  js := [(1, 759039), (2, 80634), (3, 7800), (4, 464), (5, 25)],
  Y := -3641814, P := 0, Q := 243936 }

def case_191_11_d134_1 : LP := {
  n := 191, M := 4194304, xs := evenXs 191 134,
  slo := 4194303, shi := 4194303,
  js := [(1, 149541), (2, 15834), (3, 1542), (4, 91), (5, 5)],
  Y := -728091, P := 0, Q := 0 }

def case_191_11_d134_2 : LP := {
  n := 191, M := 4194304, xs := fullXs 191 134,
  slo := 1048575, shi := 1048575,
  js := [(1, 82719019), (2, 8348590), (3, 796720), (4, 49738), (5, 2725)],
  Y := -403177528, P := 72936864, Q := 0 }

def cases_191_11_d134 : List LP := [case_191_11_d134_0, case_191_11_d134_1, case_191_11_d134_2]

theorem cell_191_11_d134 : cellOK 191 11 134 cases_191_11_d134 = true := by
  decide +kernel

theorem noCode_191_11_d134 : ∀ h, 11 - 191 / 2 ≤ h → h ≤ 11 → ∀ A, ¬ DelsarteH 191 11 134 h A :=
  cellOK_semantic 191 11 134 cases_191_11_d134 cell_191_11_d134

/-! Cell [192,7]_4: live d_UB = 140, certified d_UB <= 139 (N1 unconditional). -/
def case_192_7_d140_0 : LP := {
  n := 192, M := 16384, xs := fullXs 192 140,
  slo := 7167, shi := 10239,
  js := [(1, 1035), (2, 58), (3, 3)],
  Y := -9504, P := 4576, Q := 0 }

def case_192_7_d140_1 : LP := {
  n := 192, M := 16384, xs := evenXs 192 140,
  slo := 16383, shi := 16383,
  js := [(1, 983), (2, 62), (3, 3)],
  Y := -6464, P := 0, Q := 0 }

def case_192_7_d140_2 : LP := {
  n := 192, M := 16384, xs := fullXs 192 140,
  slo := 4095, shi := 4095,
  js := [(1, 1243), (2, 74), (3, 3)],
  Y := -10656, P := 6240, Q := 0 }

def cases_192_7_d140 : List LP := [case_192_7_d140_0, case_192_7_d140_1, case_192_7_d140_2]

theorem cell_192_7_d140 : cellOK 192 7 140 cases_192_7_d140 = true := by
  decide +kernel

theorem noCode_192_7_d140 : ∀ h, 7 - 192 / 2 ≤ h → h ≤ 7 → ∀ A, ¬ DelsarteH 192 7 140 h A :=
  cellOK_semantic 192 7 140 cases_192_7_d140 cell_192_7_d140

/-! Cell [193,7]_4: live d_UB = 141, certified d_UB <= 140 (N1 unconditional). -/
def case_193_7_d141_0 : LP := {
  n := 193, M := 16384, xs := fullXs 193 141,
  slo := 7167, shi := 10239,
  js := [(1, 1320), (2, 77), (3, 3)],
  Y := -11976, P := 0, Q := 6240 }

def case_193_7_d141_1 : LP := {
  n := 193, M := 16384, xs := evenXs 193 141,
  slo := 16383, shi := 16383,
  js := [(1, 536), (2, 31), (3, 1)],
  Y := -4216, P := 0, Q := 0 }

def case_193_7_d141_2 : LP := {
  n := 193, M := 16384, xs := fullXs 193 141,
  slo := 4095, shi := 4095,
  js := [(1, 1048), (2, 65), (3, 3)],
  Y := -7512, P := 416, Q := 0 }

def cases_193_7_d141 : List LP := [case_193_7_d141_0, case_193_7_d141_1, case_193_7_d141_2]

theorem cell_193_7_d141 : cellOK 193 7 141 cases_193_7_d141 = true := by
  decide +kernel

theorem noCode_193_7_d141 : ∀ h, 7 - 193 / 2 ≤ h → h ≤ 7 → ∀ A, ¬ DelsarteH 193 7 141 h A :=
  cellOK_semantic 193 7 141 cases_193_7_d141 cell_193_7_d141

/-! Cell [193,19]_4: live d_UB = 127, certified d_UB <= 126 (N1 unconditional). -/
def case_193_19_d127_0 : LP := {
  n := 193, M := 274877906944, xs := fullXs 193 127,
  slo := 120259084287, shi := 171798691839,
  js := [(1, 1063636488), (2, 170096487), (3, 30530279), (4, 3892431), (5, 529527), (6, 50685), (7, 5229), (8, 301), (9, 21)],
  Y := -2403335880, P := 0, Q := 0 }

def case_193_19_d127_1 : LP := {
  n := 193, M := 274877906944, xs := evenXs 193 127,
  slo := 274877906943, shi := 274877906943,
  js := [(1, 35772643192), (2, 6121124581), (3, 925854457), (4, 120942877), (5, 14162665), (6, 1402775), (7, 117635), (8, 7175), (9, 315)],
  Y := -127855825240, P := 0, Q := 0 }

def case_193_19_d127_2 : LP := {
  n := 193, M := 274877906944, xs := fullXs 193 127,
  slo := 68719476735, shi := 68719476735,
  js := [(1, 1063636488), (2, 170096487), (3, 30530279), (4, 3892431), (5, 529527), (6, 50685), (7, 5229), (8, 301), (9, 21)],
  Y := -2403335880, P := 0, Q := 0 }

def cases_193_19_d127 : List LP := [case_193_19_d127_0, case_193_19_d127_1, case_193_19_d127_2]

theorem cell_193_19_d127 : cellOK 193 19 127 cases_193_19_d127 = true := by
  decide +kernel

theorem noCode_193_19_d127 : ∀ h, 19 - 193 / 2 ≤ h → h ≤ 19 → ∀ A, ¬ DelsarteH 193 19 127 h A :=
  cellOK_semantic 193 19 127 cases_193_19_d127 cell_193_19_d127

/-! Cell [194,7]_4: live d_UB = 142, certified d_UB <= 141 (N1 unconditional). -/
def case_194_7_d142_0 : LP := {
  n := 194, M := 16384, xs := fullXs 194 142,
  slo := 7167, shi := 10239,
  js := [(1, 2894), (2, 178), (3, 7)],
  Y := -21114, P := 1040, Q := 0 }

def case_194_7_d142_1 : LP := {
  n := 194, M := 16384, xs := evenXs 194 142,
  slo := 16383, shi := 16383,
  js := [(1, 1116), (2, 68), (3, 3)],
  Y := -8628, P := 0, Q := 0 }

def case_194_7_d142_2 : LP := {
  n := 194, M := 16384, xs := fullXs 194 142,
  slo := 4095, shi := 4095,
  js := [(1, 1400), (2, 80), (3, 3)],
  Y := -13376, P := 6240, Q := 0 }

def cases_194_7_d142 : List LP := [case_194_7_d142_0, case_194_7_d142_1, case_194_7_d142_2]

theorem cell_194_7_d142 : cellOK 194 7 142 cases_194_7_d142 = true := by
  decide +kernel

theorem noCode_194_7_d142 : ∀ h, 7 - 194 / 2 ≤ h → h ≤ 7 → ∀ A, ¬ DelsarteH 194 7 142 h A :=
  cellOK_semantic 194 7 142 cases_194_7_d142 cell_194_7_d142

/-! Cell [195,7]_4: live d_UB = 143, certified d_UB <= 142 (N1 unconditional). -/
def case_195_7_d143_0 : LP := {
  n := 195, M := 16384, xs := fullXs 195 143,
  slo := 7167, shi := 10239,
  js := [(1, 3079), (2, 185), (3, 7)],
  Y := -24193, P := 0, Q := 1040 }

def case_195_7_d143_1 : LP := {
  n := 195, M := 16384, xs := evenXs 195 143,
  slo := 16383, shi := 16383,
  js := [(1, 2187), (2, 115), (3, 3)],
  Y := -16875, P := 0, Q := 0 }

def case_195_7_d143_2 : LP := {
  n := 195, M := 16384, xs := fullXs 195 143,
  slo := 4095, shi := 4095,
  js := [(1, 417), (2, 25), (3, 1)],
  Y := -3289, P := 0, Q := 0 }

def cases_195_7_d143 : List LP := [case_195_7_d143_0, case_195_7_d143_1, case_195_7_d143_2]

theorem cell_195_7_d143 : cellOK 195 7 143 cases_195_7_d143 = true := by
  decide +kernel

theorem noCode_195_7_d143 : ∀ h, 7 - 195 / 2 ≤ h → h ≤ 7 → ∀ A, ¬ DelsarteH 195 7 143 h A :=
  cellOK_semantic 195 7 143 cases_195_7_d143 cell_195_7_d143

/-! Cell [195,10]_4: live d_UB = 139, certified d_UB <= 138 (N1 unconditional). -/
def case_195_10_d139_0 : LP := {
  n := 195, M := 1048576, xs := fullXs 195 139,
  slo := 458751, shi := 655359,
  js := [(1, 217021316), (2, 18418988), (3, 1428820), (4, 61831), (5, 1135)],
  Y := -983970620, P := 0, Q := 76190400 }

def case_195_10_d139_1 : LP := {
  n := 195, M := 1048576, xs := evenXs 195 139,
  slo := 1048575, shi := 1048575,
  js := [(1, 33454), (2, 2434), (3, 174), (4, 3)],
  Y := -93250, P := 0, Q := 0 }

def case_195_10_d139_2 : LP := {
  n := 195, M := 1048576, xs := fullXs 195 139,
  slo := 262143, shi := 262143,
  js := [(1, 217021316), (2, 18418988), (3, 1428820), (4, 61831), (5, 1135)],
  Y := -983970620, P := 0, Q := 76190400 }

def cases_195_10_d139 : List LP := [case_195_10_d139_0, case_195_10_d139_1, case_195_10_d139_2]

theorem cell_195_10_d139 : cellOK 195 10 139 cases_195_10_d139 = true := by
  decide +kernel

theorem noCode_195_10_d139 : ∀ h, 10 - 195 / 2 ≤ h → h ≤ 10 → ∀ A, ¬ DelsarteH 195 10 139 h A :=
  cellOK_semantic 195 10 139 cases_195_10_d139 cell_195_10_d139

/-! Cell [199,10]_4: live d_UB = 142, certified d_UB <= 141 (N1 unconditional). -/
def case_199_10_d142_0 : LP := {
  n := 199, M := 1048576, xs := fullXs 199 142,
  slo := 458751, shi := 655359,
  js := [(1, 269567793), (2, 21846102), (3, 1702422), (4, 70251), (5, 1195)],
  Y := -1190685969, P := 97935552, Q := 0 }

def case_199_10_d142_1 : LP := {
  n := 199, M := 1048576, xs := evenXs 199 142,
  slo := 1048575, shi := 1048575,
  js := [(1, 1114695), (2, 98958), (3, 7218), (4, 291), (5, 5)],
  Y := -4599873, P := 0, Q := 0 }

def case_199_10_d142_2 : LP := {
  n := 199, M := 1048576, xs := fullXs 199 142,
  slo := 262143, shi := 262143,
  js := [(1, 2017895), (2, 140278), (3, 10834), (4, 375), (5, 5)],
  Y := -11325501, P := 15247232, Q := 0 }

def cases_199_10_d142 : List LP := [case_199_10_d142_0, case_199_10_d142_1, case_199_10_d142_2]

theorem cell_199_10_d142 : cellOK 199 10 142 cases_199_10_d142 = true := by
  decide +kernel

theorem noCode_199_10_d142 : ∀ h, 10 - 199 / 2 ≤ h → h ≤ 10 → ∀ A, ¬ DelsarteH 199 10 142 h A :=
  cellOK_semantic 199 10 142 cases_199_10_d142 cell_199_10_d142

/-! Cell [201,7]_4: live d_UB = 147, certified d_UB <= 146 (N1 unconditional). -/
def case_201_7_d147_0 : LP := {
  n := 201, M := 16384, xs := fullXs 201 147,
  slo := 7167, shi := 10239,
  js := [(1, 1356), (2, 77), (3, 3)],
  Y := -12852, P := 0, Q := 6240 }

def case_201_7_d147_1 : LP := {
  n := 201, M := 16384, xs := evenXs 201 147,
  slo := 16383, shi := 16383,
  js := [(1, 548), (2, 31), (3, 1)],
  Y := -4572, P := 0, Q := 0 }

def case_201_7_d147_2 : LP := {
  n := 201, M := 16384, xs := fullXs 201 147,
  slo := 4095, shi := 4095,
  js := [(1, 380), (2, 23), (3, 1)],
  Y := -2740, P := 0, Q := 0 }

def cases_201_7_d147 : List LP := [case_201_7_d147_0, case_201_7_d147_1, case_201_7_d147_2]

theorem cell_201_7_d147 : cellOK 201 7 147 cases_201_7_d147 = true := by
  decide +kernel

theorem noCode_201_7_d147 : ∀ h, 7 - 201 / 2 ≤ h → h ≤ 7 → ∀ A, ¬ DelsarteH 201 7 147 h A :=
  cellOK_semantic 201 7 147 cases_201_7_d147 cell_201_7_d147

/-! Cell [202,7]_4: live d_UB = 148, certified d_UB <= 147 (N1 unconditional). -/
def case_202_7_d148_0 : LP := {
  n := 202, M := 16384, xs := fullXs 202 148,
  slo := 7167, shi := 10239,
  js := [(1, 2978), (2, 178), (3, 7)],
  Y := -23138, P := 1040, Q := 0 }

def case_202_7_d148_1 : LP := {
  n := 202, M := 16384, xs := evenXs 202 148,
  slo := 16383, shi := 16383,
  js := [(1, 1152), (2, 68), (3, 3)],
  Y := -9396, P := 0, Q := 0 }

def case_202_7_d148_2 : LP := {
  n := 202, M := 16384, xs := fullXs 202 148,
  slo := 4095, shi := 4095,
  js := [(1, 580), (2, 32), (3, 1)],
  Y := -5152, P := 2720, Q := 0 }

def cases_202_7_d148 : List LP := [case_202_7_d148_0, case_202_7_d148_1, case_202_7_d148_2]

theorem cell_202_7_d148 : cellOK 202 7 148 cases_202_7_d148 = true := by
  decide +kernel

theorem noCode_202_7_d148 : ∀ h, 7 - 202 / 2 ≤ h → h ≤ 7 → ∀ A, ¬ DelsarteH 202 7 148 h A :=
  cellOK_semantic 202 7 148 cases_202_7_d148 cell_202_7_d148

/-! Cell [203,11]_4: live d_UB = 143, certified d_UB <= 142 (N1 unconditional). -/
def case_203_11_d143_0 : LP := {
  n := 203, M := 4194304, xs := fullXs 203 143,
  slo := 1835007, shi := 2621439,
  js := [(1, 200114), (2, 20780), (3, 1844), (4, 107), (5, 5)],
  Y := -1005326, P := 0, Q := 0 }

def case_203_11_d143_1 : LP := {
  n := 203, M := 4194304, xs := evenXs 203 143,
  slo := 4194303, shi := 4194303,
  js := [(1, 376206), (2, 34888), (3, 2784), (4, 159), (5, 5)],
  Y := -2087442, P := 0, Q := 0 }

def case_203_11_d143_2 : LP := {
  n := 203, M := 4194304, xs := fullXs 203 143,
  slo := 1048575, shi := 1048575,
  js := [(1, 3524702), (2, 357322), (3, 31866), (4, 1887), (5, 90)],
  Y := -18649356, P := 1157728, Q := 0 }

def cases_203_11_d143 : List LP := [case_203_11_d143_0, case_203_11_d143_1, case_203_11_d143_2]

theorem cell_203_11_d143 : cellOK 203 11 143 cases_203_11_d143 = true := by
  decide +kernel

theorem noCode_203_11_d143 : ∀ h, 11 - 203 / 2 ≤ h → h ≤ 11 → ∀ A, ¬ DelsarteH 203 11 143 h A :=
  cellOK_semantic 203 11 143 cases_203_11_d143 cell_203_11_d143

/-! Cell [204,11]_4: live d_UB = 144, certified d_UB <= 143 (N1 unconditional). -/
def case_204_11_d144_0 : LP := {
  n := 204, M := 4194304, xs := fullXs 204 144,
  slo := 1835007, shi := 2621439,
  js := [(1, 142534), (2, 14600), (3, 1236), (4, 72), (5, 3)],
  Y := -746424, P := 0, Q := 0 }

def case_204_11_d144_1 : LP := {
  n := 204, M := 4194304, xs := evenXs 204 144,
  slo := 4194303, shi := 4194303,
  js := [(1, 663090), (2, 66440), (3, 5712), (4, 336), (5, 15)],
  Y := -3791232, P := 0, Q := 0 }

def case_204_11_d144_2 : LP := {
  n := 204, M := 4194304, xs := fullXs 204 144,
  slo := 1048575, shi := 1048575,
  js := [(1, 750076), (2, 78466), (3, 6570), (4, 378), (5, 15)],
  Y := -3880966, P := 210496, Q := 0 }

def cases_204_11_d144 : List LP := [case_204_11_d144_0, case_204_11_d144_1, case_204_11_d144_2]

theorem cell_204_11_d144 : cellOK 204 11 144 cases_204_11_d144 = true := by
  decide +kernel

theorem noCode_204_11_d144 : ∀ h, 11 - 204 / 2 ≤ h → h ≤ 11 → ∀ A, ¬ DelsarteH 204 11 144 h A :=
  cellOK_semantic 204 11 144 cases_204_11_d144 cell_204_11_d144

/-! Cell [205,7]_4: live d_UB = 150, certified d_UB <= 149 (N1 unconditional). -/
def case_205_7_d150_0 : LP := {
  n := 205, M := 16384, xs := fullXs 205 150,
  slo := 7167, shi := 10239,
  js := [(1, 1374), (2, 77), (3, 3)],
  Y := -13290, P := 6240, Q := 0 }

def case_205_7_d150_1 : LP := {
  n := 205, M := 16384, xs := evenXs 205 150,
  slo := 16383, shi := 16383,
  js := [(1, 1102), (2, 65), (3, 3)],
  Y := -8610, P := 0, Q := 0 }

def case_205_7_d150_2 : LP := {
  n := 205, M := 16384, xs := fullXs 205 150,
  slo := 4095, shi := 4095,
  js := [(1, 554), (2, 31), (3, 1)],
  Y := -4750, P := 2720, Q := 0 }

def cases_205_7_d150 : List LP := [case_205_7_d150_0, case_205_7_d150_1, case_205_7_d150_2]

theorem cell_205_7_d150 : cellOK 205 7 150 cases_205_7_d150 = true := by
  decide +kernel

theorem noCode_205_7_d150 : ∀ h, 7 - 205 / 2 ≤ h → h ≤ 7 → ∀ A, ¬ DelsarteH 205 7 150 h A :=
  cellOK_semantic 205 7 150 cases_205_7_d150 cell_205_7_d150

/-! Cell [205,8]_4: live d_UB = 148, certified d_UB <= 147 (N1 unconditional). -/
def case_205_8_d148_0 : LP := {
  n := 205, M := 65536, xs := fullXs 205 148,
  slo := 28671, shi := 40959,
  js := [(1, 2060), (2, 100), (3, 9)],
  Y := -6354, P := 1144, Q := 0 }

def case_205_8_d148_1 : LP := {
  n := 205, M := 65536, xs := evenXs 205 148,
  slo := 65535, shi := 65535,
  js := [(1, 702), (2, 41), (3, 3)],
  Y := -1890, P := 0, Q := 0 }

def case_205_8_d148_2 : LP := {
  n := 205, M := 65536, xs := fullXs 205 148,
  slo := 16383, shi := 16383,
  js := [(1, 782), (2, 37), (3, 3)],
  Y := -4362, P := 4576, Q := 0 }

def cases_205_8_d148 : List LP := [case_205_8_d148_0, case_205_8_d148_1, case_205_8_d148_2]

theorem cell_205_8_d148 : cellOK 205 8 148 cases_205_8_d148 = true := by
  decide +kernel

theorem noCode_205_8_d148 : ∀ h, 8 - 205 / 2 ≤ h → h ≤ 8 → ∀ A, ¬ DelsarteH 205 8 148 h A :=
  cellOK_semantic 205 8 148 cases_205_8_d148 cell_205_8_d148

/-! Cell [206,7]_4: live d_UB = 151, certified d_UB <= 150 (N1 unconditional). -/
def case_206_7_d151_0 : LP := {
  n := 206, M := 16384, xs := fullXs 206 151,
  slo := 7167, shi := 10239,
  js := [(1, 1454), (2, 80), (3, 3)],
  Y := -14744, P := 0, Q := 6240 }

def case_206_7_d151_1 : LP := {
  n := 206, M := 16384, xs := evenXs 206 151,
  slo := 16383, shi := 16383,
  js := [(1, 2126), (2, 112), (3, 3)],
  Y := -16632, P := 0, Q := 0 }

def case_206_7_d151_2 : LP := {
  n := 206, M := 16384, xs := fullXs 206 151,
  slo := 4095, shi := 4095,
  js := [(1, 3020), (2, 178), (3, 7)],
  Y := -24150, P := 0, Q := 1040 }

def cases_206_7_d151 : List LP := [case_206_7_d151_0, case_206_7_d151_1, case_206_7_d151_2]

theorem cell_206_7_d151 : cellOK 206 7 151 cases_206_7_d151 = true := by
  decide +kernel

theorem noCode_206_7_d151 : ∀ h, 7 - 206 / 2 ≤ h → h ≤ 7 → ∀ A, ¬ DelsarteH 206 7 151 h A :=
  cellOK_semantic 206 7 151 cases_206_7_d151 cell_206_7_d151

/-! Cell [206,9]_4: live d_UB = 148, certified d_UB <= 147 (N1 unconditional). -/
def case_206_9_d148_0 : LP := {
  n := 206, M := 262144, xs := fullXs 206 148,
  slo := 114687, shi := 163839,
  js := [(1, 6541570), (2, 374466), (3, 32543), (4, 551)],
  Y := -19636555, P := 3226080, Q := 0 }

def case_206_9_d148_1 : LP := {
  n := 206, M := 262144, xs := evenXs 206 148,
  slo := 262143, shi := 262143,
  js := [(1, 12150), (2, 814), (3, 61), (4, 1)],
  Y := -32445, P := 0, Q := 0 }

def case_206_9_d148_2 : LP := {
  n := 206, M := 262144, xs := fullXs 206 148,
  slo := 65535, shi := 65535,
  js := [(1, 698), (2, 28), (3, 3)],
  Y := -2268, P := 4576, Q := 0 }

def cases_206_9_d148 : List LP := [case_206_9_d148_0, case_206_9_d148_1, case_206_9_d148_2]

theorem cell_206_9_d148 : cellOK 206 9 148 cases_206_9_d148 = true := by
  decide +kernel

theorem noCode_206_9_d148 : ∀ h, 9 - 206 / 2 ≤ h → h ≤ 9 → ∀ A, ¬ DelsarteH 206 9 148 h A :=
  cellOK_semantic 206 9 148 cases_206_9_d148 cell_206_9_d148

/-! Cell [207,7]_4: live d_UB = 152, certified d_UB <= 151 (N1 unconditional). -/
def case_207_7_d152_0 : LP := {
  n := 207, M := 16384, xs := fullXs 207 152,
  slo := 7167, shi := 10239,
  js := [(1, 3205), (2, 185), (3, 7)],
  Y := -27355, P := 1040, Q := 0 }

def case_207_7_d152_1 : LP := {
  n := 207, M := 16384, xs := evenXs 207 152,
  slo := 16383, shi := 16383,
  js := [(1, 499), (2, 29), (3, 1)],
  Y := -3839, P := 0, Q := 0 }

def case_207_7_d152_2 : LP := {
  n := 207, M := 16384, xs := fullXs 207 152,
  slo := 4095, shi := 4095,
  js := [(1, 619), (2, 33), (3, 1)],
  Y := -5955, P := 2720, Q := 0 }

def cases_207_7_d152 : List LP := [case_207_7_d152_0, case_207_7_d152_1, case_207_7_d152_2]

theorem cell_207_7_d152 : cellOK 207 7 152 cases_207_7_d152 = true := by
  decide +kernel

theorem noCode_207_7_d152 : ∀ h, 7 - 207 / 2 ≤ h → h ≤ 7 → ∀ A, ¬ DelsarteH 207 7 152 h A :=
  cellOK_semantic 207 7 152 cases_207_7_d152 cell_207_7_d152

/-! Cell [207,11]_4: live d_UB = 146, certified d_UB <= 145 (N1 unconditional). -/
def case_207_11_d146_0 : LP := {
  n := 207, M := 4194304, xs := fullXs 207 146,
  slo := 1835007, shi := 2621439,
  js := [(1, 210517), (2, 21382), (3, 1874), (4, 107), (5, 5)],
  Y := -1118947, P := 0, Q := 0 }

def case_207_11_d146_1 : LP := {
  n := 207, M := 4194304, xs := evenXs 207 146,
  slo := 4194303, shi := 4194303,
  js := [(1, 626923), (2, 62534), (3, 5466), (4, 321), (5, 15)],
  Y := -3460581, P := 0, Q := 0 }

def case_207_11_d146_2 : LP := {
  n := 207, M := 4194304, xs := fullXs 207 146,
  slo := 1048575, shi := 1048575,
  js := [(1, 28087691), (2, 2902754), (3, 253450), (4, 14251), (5, 655)],
  Y := -150754823, P := 6946368, Q := 0 }

def cases_207_11_d146 : List LP := [case_207_11_d146_0, case_207_11_d146_1, case_207_11_d146_2]

theorem cell_207_11_d146 : cellOK 207 11 146 cases_207_11_d146 = true := by
  decide +kernel

theorem noCode_207_11_d146 : ∀ h, 11 - 207 / 2 ≤ h → h ≤ 11 → ∀ A, ¬ DelsarteH 207 11 146 h A :=
  cellOK_semantic 207 11 146 cases_207_11_d146 cell_207_11_d146

/-! Cell [209,7]_4: live d_UB = 153, certified d_UB <= 152 (N1 unconditional). -/
def case_209_7_d153_0 : LP := {
  n := 209, M := 16384, xs := fullXs 209 153,
  slo := 7167, shi := 10239,
  js := [(1, 1392), (2, 77), (3, 3)],
  Y := -13728, P := 0, Q := 6240 }

def case_209_7_d153_1 : LP := {
  n := 209, M := 16384, xs := evenXs 209 153,
  slo := 16383, shi := 16383,
  js := [(1, 2032), (2, 109), (3, 3)],
  Y := -15136, P := 0, Q := 0 }

def case_209_7_d153_2 : LP := {
  n := 209, M := 16384, xs := fullXs 209 153,
  slo := 4095, shi := 4095,
  js := [(1, 2884), (2, 171), (3, 7)],
  Y := -22100, P := 0, Q := 1040 }

def cases_209_7_d153 : List LP := [case_209_7_d153_0, case_209_7_d153_1, case_209_7_d153_2]

theorem cell_209_7_d153 : cellOK 209 7 153 cases_209_7_d153 = true := by
  decide +kernel

theorem noCode_209_7_d153 : ∀ h, 7 - 209 / 2 ≤ h → h ≤ 7 → ∀ A, ¬ DelsarteH 209 7 153 h A :=
  cellOK_semantic 209 7 153 cases_209_7_d153 cell_209_7_d153

/-! Cell [210,7]_4: live d_UB = 154, certified d_UB <= 153 (N1 unconditional). -/
def case_210_7_d154_0 : LP := {
  n := 210, M := 16384, xs := fullXs 210 154,
  slo := 7167, shi := 10239,
  js := [(1, 3062), (2, 178), (3, 7)],
  Y := -25162, P := 1040, Q := 0 }

def case_210_7_d154_1 : LP := {
  n := 210, M := 16384, xs := evenXs 210 154,
  slo := 16383, shi := 16383,
  js := [(1, 476), (2, 28), (3, 1)],
  Y := -3500, P := 0, Q := 0 }

def case_210_7_d154_2 : LP := {
  n := 210, M := 16384, xs := fullXs 210 154,
  slo := 4095, shi := 4095,
  js := [(1, 592), (2, 32), (3, 1)],
  Y := -5520, P := 2720, Q := 0 }

def cases_210_7_d154 : List LP := [case_210_7_d154_0, case_210_7_d154_1, case_210_7_d154_2]

theorem cell_210_7_d154 : cellOK 210 7 154 cases_210_7_d154 = true := by
  decide +kernel

theorem noCode_210_7_d154 : ∀ h, 7 - 210 / 2 ≤ h → h ≤ 7 → ∀ A, ¬ DelsarteH 210 7 154 h A :=
  cellOK_semantic 210 7 154 cases_210_7_d154 cell_210_7_d154

/-! Cell [211,7]_4: live d_UB = 155, certified d_UB <= 154 (N1 unconditional). -/
def case_211_7_d155_0 : LP := {
  n := 211, M := 16384, xs := fullXs 211 155,
  slo := 7167, shi := 10239,
  js := [(1, 1555), (2, 83), (3, 3)],
  Y := -16755, P := 0, Q := 6240 }

def case_211_7_d155_1 : LP := {
  n := 211, M := 16384, xs := evenXs 211 155,
  slo := 16383, shi := 16383,
  js := [(1, 2707), (2, 131), (3, 3)],
  Y := -20067, P := 0, Q := 0 }

def case_211_7_d155_2 : LP := {
  n := 211, M := 16384, xs := fullXs 211 155,
  slo := 4095, shi := 4095,
  js := [(1, 1451), (2, 83), (3, 3)],
  Y := -11867, P := 0, Q := 0 }

def cases_211_7_d155 : List LP := [case_211_7_d155_0, case_211_7_d155_1, case_211_7_d155_2]

theorem cell_211_7_d155 : cellOK 211 7 155 cases_211_7_d155 = true := by
  decide +kernel

theorem noCode_211_7_d155 : ∀ h, 7 - 211 / 2 ≤ h → h ≤ 7 → ∀ A, ¬ DelsarteH 211 7 155 h A :=
  cellOK_semantic 211 7 155 cases_211_7_d155 cell_211_7_d155

/-! Cell [213,7]_4: live d_UB = 156, certified d_UB <= 155 (N1 unconditional). -/
def case_213_7_d156_0 : LP := {
  n := 213, M := 16384, xs := fullXs 213 156,
  slo := 7167, shi := 10239,
  js := [(1, 1410), (2, 77), (3, 3)],
  Y := -14166, P := 6240, Q := 0 }

def case_213_7_d156_1 : LP := {
  n := 213, M := 16384, xs := evenXs 213 156,
  slo := 16383, shi := 16383,
  js := [(1, 1138), (2, 65), (3, 3)],
  Y := -9342, P := 0, Q := 0 }

def case_213_7_d156_2 : LP := {
  n := 213, M := 16384, xs := fullXs 213 156,
  slo := 4095, shi := 4095,
  js := [(1, 566), (2, 31), (3, 1)],
  Y := -5106, P := 2720, Q := 0 }

def cases_213_7_d156 : List LP := [case_213_7_d156_0, case_213_7_d156_1, case_213_7_d156_2]

theorem cell_213_7_d156 : cellOK 213 7 156 cases_213_7_d156 = true := by
  decide +kernel

theorem noCode_213_7_d156 : ∀ h, 7 - 213 / 2 ≤ h → h ≤ 7 → ∀ A, ¬ DelsarteH 213 7 156 h A :=
  cellOK_semantic 213 7 156 cases_213_7_d156 cell_213_7_d156

/-! Cell [214,7]_4: live d_UB = 157, certified d_UB <= 156 (N1 unconditional). -/
def case_214_7_d157_0 : LP := {
  n := 214, M := 16384, xs := fullXs 214 157,
  slo := 7167, shi := 10239,
  js := [(1, 1490), (2, 80), (3, 3)],
  Y := -15656, P := 0, Q := 6240 }

def case_214_7_d157_1 : LP := {
  n := 214, M := 16384, xs := evenXs 214 157,
  slo := 16383, shi := 16383,
  js := [(1, 2162), (2, 112), (3, 3)],
  Y := -17928, P := 0, Q := 0 }

def case_214_7_d157_2 : LP := {
  n := 214, M := 16384, xs := fullXs 214 157,
  slo := 4095, shi := 4095,
  js := [(1, 3104), (2, 178), (3, 7)],
  Y := -26174, P := 0, Q := 1040 }

def cases_214_7_d157 : List LP := [case_214_7_d157_0, case_214_7_d157_1, case_214_7_d157_2]

theorem cell_214_7_d157 : cellOK 214 7 157 cases_214_7_d157 = true := by
  decide +kernel

theorem noCode_214_7_d157 : ∀ h, 7 - 214 / 2 ≤ h → h ≤ 7 → ∀ A, ¬ DelsarteH 214 7 157 h A :=
  cellOK_semantic 214 7 157 cases_214_7_d157 cell_214_7_d157

/-! Cell [215,7]_4: live d_UB = 158, certified d_UB <= 157 (N1 unconditional). -/
def case_215_7_d158_0 : LP := {
  n := 215, M := 16384, xs := fullXs 215 158,
  slo := 7167, shi := 10239,
  js := [(1, 1469), (2, 83), (3, 3)],
  Y := -12341, P := 0, Q := 0 }

def case_215_7_d158_1 : LP := {
  n := 215, M := 16384, xs := evenXs 215 158,
  slo := 16383, shi := 16383,
  js := [(1, 511), (2, 29), (3, 1)],
  Y := -4171, P := 0, Q := 0 }

def case_215_7_d158_2 : LP := {
  n := 215, M := 16384, xs := fullXs 215 158,
  slo := 4095, shi := 4095,
  js := [(1, 631), (2, 33), (3, 1)],
  Y := -6335, P := 2720, Q := 0 }

def cases_215_7_d158 : List LP := [case_215_7_d158_0, case_215_7_d158_1, case_215_7_d158_2]

theorem cell_215_7_d158 : cellOK 215 7 158 cases_215_7_d158 = true := by
  decide +kernel

theorem noCode_215_7_d158 : ∀ h, 7 - 215 / 2 ≤ h → h ≤ 7 → ∀ A, ¬ DelsarteH 215 7 158 h A :=
  cellOK_semantic 215 7 158 cases_215_7_d158 cell_215_7_d158

/-! Cell [215,15]_4: live d_UB = 147, certified d_UB <= 146 (N1 unconditional). -/
def case_215_15_d147_0 : LP := {
  n := 215, M := 1073741824, xs := fullXs 215 147,
  slo := 469762047, shi := 671088639,
  js := [(1, 36316491), (2, 4694599), (3, 585107), (4, 54651), (5, 4855), (6, 275), (7, 15)],
  Y := -150926015, P := 0, Q := 9951744 }

def case_215_15_d147_1 : LP := {
  n := 215, M := 1073741824, xs := evenXs 215 147,
  slo := 1073741823, shi := 1073741823,
  js := [(1, 565263613), (2, 73135261), (3, 8262149), (4, 752777), (5, 55985), (6, 3105), (7, 105)],
  Y := -2592981685, P := 0, Q := 0 }

def case_215_15_d147_2 : LP := {
  n := 215, M := 1073741824, xs := fullXs 215 147,
  slo := 268435455, shi := 268435455,
  js := [(1, 106701712), (2, 14763029), (3, 1814592), (4, 171781), (5, 14600), (6, 825), (7, 40)],
  Y := -414377649, P := 54734592, Q := 0 }

def cases_215_15_d147 : List LP := [case_215_15_d147_0, case_215_15_d147_1, case_215_15_d147_2]

theorem cell_215_15_d147 : cellOK 215 15 147 cases_215_15_d147 = true := by
  decide +kernel

theorem noCode_215_15_d147 : ∀ h, 15 - 215 / 2 ≤ h → h ≤ 15 → ∀ A, ¬ DelsarteH 215 15 147 h A :=
  cellOK_semantic 215 15 147 cases_215_15_d147 cell_215_15_d147

/-! Cell [216,7]_4: live d_UB = 159, certified d_UB <= 158 (N1 unconditional). -/
def case_216_7_d159_0 : LP := {
  n := 216, M := 16384, xs := fullXs 216 159,
  slo := 7167, shi := 10239,
  js := [(1, 2395), (2, 131), (3, 4)],
  Y := -19660, P := 0, Q := 680 }

def case_216_7_d159_1 : LP := {
  n := 216, M := 16384, xs := evenXs 216 159,
  slo := 16383, shi := 16383,
  js := [(1, 1129), (2, 50), (3, 1)],
  Y := -8088, P := 0, Q := 0 }

def case_216_7_d159_2 : LP := {
  n := 216, M := 16384, xs := fullXs 216 159,
  slo := 4095, shi := 4095,
  js := [(1, 1707), (2, 94), (3, 3)],
  Y := -14184, P := 0, Q := 0 }

def cases_216_7_d159 : List LP := [case_216_7_d159_0, case_216_7_d159_1, case_216_7_d159_2]

theorem cell_216_7_d159 : cellOK 216 7 159 cases_216_7_d159 = true := by
  decide +kernel

theorem noCode_216_7_d159 : ∀ h, 7 - 216 / 2 ≤ h → h ≤ 7 → ∀ A, ¬ DelsarteH 216 7 159 h A :=
  cellOK_semantic 216 7 159 cases_216_7_d159 cell_216_7_d159

/-! Cell [217,7]_4: live d_UB = 160, certified d_UB <= 158 (N1 unconditional). -/
def case_217_7_d160_0 : LP := {
  n := 217, M := 16384, xs := fullXs 217 160,
  slo := 7167, shi := 10239,
  js := [(1, 660), (2, 35), (3, 1)],
  Y := -5420, P := 0, Q := 0 }

def case_217_7_d160_1 : LP := {
  n := 217, M := 16384, xs := evenXs 217 160,
  slo := 16383, shi := 16383,
  js := [(1, 2068), (2, 109), (3, 3)],
  Y := -16396, P := 0, Q := 0 }

def case_217_7_d160_2 : LP := {
  n := 217, M := 16384, xs := fullXs 217 160,
  slo := 4095, shi := 4095,
  js := [(1, 2516), (2, 121), (3, 3)],
  Y := -25116, P := 10336, Q := 0 }

def cases_217_7_d160 : List LP := [case_217_7_d160_0, case_217_7_d160_1, case_217_7_d160_2]

theorem cell_217_7_d160 : cellOK 217 7 160 cases_217_7_d160 = true := by
  decide +kernel

theorem noCode_217_7_d160 : ∀ h, 7 - 217 / 2 ≤ h → h ≤ 7 → ∀ A, ¬ DelsarteH 217 7 160 h A :=
  cellOK_semantic 217 7 160 cases_217_7_d160 cell_217_7_d160

def case_217_7_d159_0 : LP := {
  n := 217, M := 16384, xs := fullXs 217 159,
  slo := 7167, shi := 10239,
  js := [(1, 1428), (2, 77), (3, 3)],
  Y := -14604, P := 0, Q := 6240 }

def case_217_7_d159_1 : LP := {
  n := 217, M := 16384, xs := evenXs 217 159,
  slo := 16383, shi := 16383,
  js := [(1, 2068), (2, 109), (3, 3)],
  Y := -16396, P := 0, Q := 0 }

def case_217_7_d159_2 : LP := {
  n := 217, M := 16384, xs := fullXs 217 159,
  slo := 4095, shi := 4095,
  js := [(1, 2968), (2, 171), (3, 7)],
  Y := -24040, P := 0, Q := 1040 }

def cases_217_7_d159 : List LP := [case_217_7_d159_0, case_217_7_d159_1, case_217_7_d159_2]

theorem cell_217_7_d159 : cellOK 217 7 159 cases_217_7_d159 = true := by
  decide +kernel

theorem noCode_217_7_d159 : ∀ h, 7 - 217 / 2 ≤ h → h ≤ 7 → ∀ A, ¬ DelsarteH 217 7 159 h A :=
  cellOK_semantic 217 7 159 cases_217_7_d159 cell_217_7_d159

/-! Cell [218,7]_4: live d_UB = 160, certified d_UB <= 159 (N1 unconditional). -/
def case_218_7_d160_0 : LP := {
  n := 218, M := 16384, xs := fullXs 218 160,
  slo := 7167, shi := 10239,
  js := [(1, 1508), (2, 80), (3, 3)],
  Y := -16112, P := 6240, Q := 0 }

def case_218_7_d160_1 : LP := {
  n := 218, M := 16384, xs := evenXs 218 160,
  slo := 16383, shi := 16383,
  js := [(1, 488), (2, 28), (3, 1)],
  Y := -3820, P := 0, Q := 0 }

def case_218_7_d160_2 : LP := {
  n := 218, M := 16384, xs := fullXs 218 160,
  slo := 4095, shi := 4095,
  js := [(1, 604), (2, 32), (3, 1)],
  Y := -5888, P := 2720, Q := 0 }

def cases_218_7_d160 : List LP := [case_218_7_d160_0, case_218_7_d160_1, case_218_7_d160_2]

theorem cell_218_7_d160 : cellOK 218 7 160 cases_218_7_d160 = true := by
  decide +kernel

theorem noCode_218_7_d160 : ∀ h, 7 - 218 / 2 ≤ h → h ≤ 7 → ∀ A, ¬ DelsarteH 218 7 160 h A :=
  cellOK_semantic 218 7 160 cases_218_7_d160 cell_218_7_d160

/-! Cell [222,16]_4: live d_UB = 151, certified d_UB <= 150 (N1 unconditional). -/
def case_222_16_d151_0 : LP := {
  n := 222, M := 4294967296, xs := fullXs 222 151,
  slo := 1879048191, shi := 2684354559,
  js := [(1, 24562668), (2, 2811192), (3, 421642), (4, 36216), (5, 3900), (6, 200), (7, 15)],
  Y := -48699144, P := 0, Q := 9951744 }

def case_222_16_d151_1 : LP := {
  n := 222, M := 4294967296, xs := evenXs 222 151,
  slo := 4294967295, shi := 4294967295,
  js := [(1, 13989984), (2, 1872300), (3, 227922), (4, 21156), (5, 1800), (6, 100), (7, 5)],
  Y := -56916108, P := 0, Q := 0 }

def case_222_16_d151_2 : LP := {
  n := 222, M := 4294967296, xs := fullXs 222 151,
  slo := 1073741823, shi := 1073741823,
  js := [(1, 68710449), (2, 9041907), (3, 1283387), (4, 116921), (5, 11595), (6, 625), (7, 40)],
  Y := -134833683, P := 54734592, Q := 0 }

def cases_222_16_d151 : List LP := [case_222_16_d151_0, case_222_16_d151_1, case_222_16_d151_2]

theorem cell_222_16_d151 : cellOK 222 16 151 cases_222_16_d151 = true := by
  decide +kernel

theorem noCode_222_16_d151 : ∀ h, 16 - 222 / 2 ≤ h → h ≤ 16 → ∀ A, ¬ DelsarteH 222 16 151 h A :=
  cellOK_semantic 222 16 151 cases_222_16_d151 cell_222_16_d151

/-! Cell [223,17]_4: live d_UB = 151, certified d_UB <= 150 (N1 unconditional). -/
def case_223_17_d151_0 : LP := {
  n := 223, M := 17179869184, xs := fullXs 223 151,
  slo := 7516192767, shi := 10737418239,
  js := [(1, 1265977176948756), (2, 154761879372564), (3, 23382654681076), (4, 2222912614606), (5, 238179521020), (6, 15415383460), (7, 1069045180), (8, 27632605)],
  Y := -2484543059743761, P := 0, Q := 470930667508224 }

def case_223_17_d151_1 : LP := {
  n := 223, M := 17179869184, xs := evenXs 223 151,
  slo := 17179869183, shi := 17179869183,
  js := [(1, 9978315), (2, 1337223), (3, 178359), (4, 16521), (5, 1545), (6, 85), (7, 5)],
  Y := -26981163, P := 0, Q := 0 }

def case_223_17_d151_2 : LP := {
  n := 223, M := 17179869184, xs := fullXs 223 151,
  slo := 4294967295, shi := 4294967295,
  js := [(1, 313321540134), (2, 43688532006), (3, 6307888494), (4, 628481172), (5, 63443170), (6, 4191290), (7, 265130), (8, 6505)],
  Y := -612637115943, P := 273782429184, Q := 0 }

def cases_223_17_d151 : List LP := [case_223_17_d151_0, case_223_17_d151_1, case_223_17_d151_2]

theorem cell_223_17_d151 : cellOK 223 17 151 cases_223_17_d151 = true := by
  decide +kernel

theorem noCode_223_17_d151 : ∀ h, 17 - 223 / 2 ≤ h → h ≤ 17 → ∀ A, ¬ DelsarteH 223 17 151 h A :=
  cellOK_semantic 223 17 151 cases_223_17_d151 cell_223_17_d151

/-! Cell [229,7]_4: live d_UB = 168, certified d_UB <= 167 (N1 unconditional). -/
def case_229_7_d168_0 : LP := {
  n := 229, M := 16384, xs := fullXs 229 168,
  slo := 7167, shi := 10239,
  js := [(1, 1482), (2, 77), (3, 3)],
  Y := -15918, P := 6240, Q := 0 }

def case_229_7_d168_1 : LP := {
  n := 229, M := 16384, xs := evenXs 229 168,
  slo := 16383, shi := 16383,
  js := [(1, 478), (2, 27), (3, 1)],
  Y := -3794, P := 0, Q := 0 }

def case_229_7_d168_2 : LP := {
  n := 229, M := 16384, xs := fullXs 229 168,
  slo := 4095, shi := 4095,
  js := [(1, 590), (2, 31), (3, 1)],
  Y := -5818, P := 2720, Q := 0 }

def cases_229_7_d168 : List LP := [case_229_7_d168_0, case_229_7_d168_1, case_229_7_d168_2]

theorem cell_229_7_d168 : cellOK 229 7 168 cases_229_7_d168 = true := by
  decide +kernel

theorem noCode_229_7_d168 : ∀ h, 7 - 229 / 2 ≤ h → h ≤ 7 → ∀ A, ¬ DelsarteH 229 7 168 h A :=
  cellOK_semantic 229 7 168 cases_229_7_d168 cell_229_7_d168

/-! Cell [233,7]_4: live d_UB = 171, certified d_UB <= 170 (N1 unconditional). -/
def case_233_7_d171_0 : LP := {
  n := 233, M := 16384, xs := fullXs 233 171,
  slo := 7167, shi := 10239,
  js := [(1, 596), (2, 31), (3, 1)],
  Y := -5996, P := 0, Q := 2720 }

def case_233_7_d171_1 : LP := {
  n := 233, M := 16384, xs := evenXs 233 171,
  slo := 16383, shi := 16383,
  js := [(1, 2140), (2, 109), (3, 3)],
  Y := -18916, P := 0, Q := 0 }

def case_233_7_d171_2 : LP := {
  n := 233, M := 16384, xs := fullXs 233 171,
  slo := 4095, shi := 4095,
  js := [(1, 3136), (2, 171), (3, 7)],
  Y := -27920, P := 0, Q := 1040 }

def cases_233_7_d171 : List LP := [case_233_7_d171_0, case_233_7_d171_1, case_233_7_d171_2]

theorem cell_233_7_d171 : cellOK 233 7 171 cases_233_7_d171 = true := by
  decide +kernel

theorem noCode_233_7_d171 : ∀ h, 7 - 233 / 2 ≤ h → h ≤ 7 → ∀ A, ¬ DelsarteH 233 7 171 h A :=
  cellOK_semantic 233 7 171 cases_233_7_d171 cell_233_7_d171

/-! Cell [234,7]_4: live d_UB = 172, certified d_UB <= 171 (N1 unconditional). -/
def case_234_7_d172_0 : LP := {
  n := 234, M := 16384, xs := fullXs 234 172,
  slo := 7167, shi := 10239,
  js := [(1, 628), (2, 32), (3, 1)],
  Y := -6624, P := 2720, Q := 0 }

def case_234_7_d172_1 : LP := {
  n := 234, M := 16384, xs := evenXs 234 172,
  slo := 16383, shi := 16383,
  js := [(1, 512), (2, 28), (3, 1)],
  Y := -4460, P := 0, Q := 0 }

def case_234_7_d172_2 : LP := {
  n := 234, M := 16384, xs := fullXs 234 172,
  slo := 4095, shi := 4095,
  js := [(1, 2252), (2, 112), (3, 3)],
  Y := -21168, P := 10336, Q := 0 }

def cases_234_7_d172 : List LP := [case_234_7_d172_0, case_234_7_d172_1, case_234_7_d172_2]

theorem cell_234_7_d172 : cellOK 234 7 172 cases_234_7_d172 = true := by
  decide +kernel

theorem noCode_234_7_d172 : ∀ h, 7 - 234 / 2 ≤ h → h ≤ 7 → ∀ A, ¬ DelsarteH 234 7 172 h A :=
  cellOK_semantic 234 7 172 cases_234_7_d172 cell_234_7_d172

/-! Cell [237,7]_4: live d_UB = 174, certified d_UB <= 173 (N1 unconditional). -/
def case_237_7_d174_0 : LP := {
  n := 237, M := 16384, xs := fullXs 237 174,
  slo := 7167, shi := 10239,
  js := [(1, 602), (2, 31), (3, 1)],
  Y := -6174, P := 2720, Q := 0 }

def case_237_7_d174_1 : LP := {
  n := 237, M := 16384, xs := evenXs 237 174,
  slo := 16383, shi := 16383,
  js := [(1, 490), (2, 27), (3, 1)],
  Y := -4102, P := 0, Q := 0 }

def case_237_7_d174_2 : LP := {
  n := 237, M := 16384, xs := fullXs 237 174,
  slo := 4095, shi := 4095,
  js := [(1, 602), (2, 31), (3, 1)],
  Y := -6174, P := 2720, Q := 0 }

def cases_237_7_d174 : List LP := [case_237_7_d174_0, case_237_7_d174_1, case_237_7_d174_2]

theorem cell_237_7_d174 : cellOK 237 7 174 cases_237_7_d174 = true := by
  decide +kernel

theorem noCode_237_7_d174 : ∀ h, 7 - 237 / 2 ≤ h → h ≤ 7 → ∀ A, ¬ DelsarteH 237 7 174 h A :=
  cellOK_semantic 237 7 174 cases_237_7_d174 cell_237_7_d174

/-! Cell [238,7]_4: live d_UB = 175, certified d_UB <= 174 (N1 unconditional). -/
def case_238_7_d175_0 : LP := {
  n := 238, M := 16384, xs := fullXs 238 175,
  slo := 7167, shi := 10239,
  js := [(1, 634), (2, 32), (3, 1)],
  Y := -6808, P := 0, Q := 2720 }

def case_238_7_d175_1 : LP := {
  n := 238, M := 16384, xs := evenXs 238 175,
  slo := 16383, shi := 16383,
  js := [(1, 2702), (2, 128), (3, 3)],
  Y := -22568, P := 0, Q := 0 }

def case_238_7_d175_2 : LP := {
  n := 238, M := 16384, xs := fullXs 238 175,
  slo := 4095, shi := 4095,
  js := [(1, 2281), (2, 123), (3, 4)],
  Y := -19237, P := 0, Q := 680 }

def cases_238_7_d175 : List LP := [case_238_7_d175_0, case_238_7_d175_1, case_238_7_d175_2]

theorem cell_238_7_d175 : cellOK 238 7 175 cases_238_7_d175 = true := by
  decide +kernel

theorem noCode_238_7_d175 : ∀ h, 7 - 238 / 2 ≤ h → h ≤ 7 → ∀ A, ¬ DelsarteH 238 7 175 h A :=
  cellOK_semantic 238 7 175 cases_238_7_d175 cell_238_7_d175

/-! Cell [239,7]_4: live d_UB = 176, certified d_UB <= 175 (N1 unconditional). -/
def case_239_7_d176_0 : LP := {
  n := 239, M := 16384, xs := fullXs 239 176,
  slo := 7167, shi := 10239,
  js := [(1, 667), (2, 33), (3, 1)],
  Y := -7475, P := 2720, Q := 0 }

def case_239_7_d176_1 : LP := {
  n := 239, M := 16384, xs := evenXs 239 176,
  slo := 16383, shi := 16383,
  js := [(1, 1961), (2, 103), (3, 3)],
  Y := -15933, P := 0, Q := 0 }

def case_239_7_d176_2 : LP := {
  n := 239, M := 16384, xs := fullXs 239 176,
  slo := 4095, shi := 4095,
  js := [(1, 2385), (2, 115), (3, 3)],
  Y := -24201, P := 10336, Q := 0 }

def cases_239_7_d176 : List LP := [case_239_7_d176_0, case_239_7_d176_1, case_239_7_d176_2]

theorem cell_239_7_d176 : cellOK 239 7 176 cases_239_7_d176 = true := by
  decide +kernel

theorem noCode_239_7_d176 : ∀ h, 7 - 239 / 2 ≤ h → h ≤ 7 → ∀ A, ¬ DelsarteH 239 7 176 h A :=
  cellOK_semantic 239 7 176 cases_239_7_d176 cell_239_7_d176

/-! Cell [244,8]_4: live d_UB = 177, certified d_UB <= 176 (N1 unconditional). -/
def case_244_8_d177_0 : LP := {
  n := 244, M := 65536, xs := fullXs 244 177,
  slo := 28671, shi := 40959,
  js := [(1, 2059), (2, 108), (3, 7)],
  Y := -8224, P := 0, Q := 1040 }

def case_244_8_d177_1 : LP := {
  n := 244, M := 65536, xs := evenXs 244 177,
  slo := 65535, shi := 65535,
  js := [(1, 1005), (2, 50), (3, 3)],
  Y := -6756, P := 0, Q := 0 }

def case_244_8_d177_2 : LP := {
  n := 244, M := 65536, xs := fullXs 244 177,
  slo := 16383, shi := 16383,
  js := [(1, 2059), (2, 108), (3, 7)],
  Y := -8224, P := 0, Q := 1040 }

def cases_244_8_d177 : List LP := [case_244_8_d177_0, case_244_8_d177_1, case_244_8_d177_2]

theorem cell_244_8_d177 : cellOK 244 8 177 cases_244_8_d177 = true := by
  decide +kernel

theorem noCode_244_8_d177 : ∀ h, 8 - 244 / 2 ≤ h → h ≤ 8 → ∀ A, ¬ DelsarteH 244 8 177 h A :=
  cellOK_semantic 244 8 177 cases_244_8_d177 cell_244_8_d177

/-! Cell [247,19]_4: live d_UB = 166, certified d_UB <= 165 (N1 unconditional). -/
def case_247_19_d166_0 : LP := {
  n := 247, M := 274877906944, xs := fullXs 247 166,
  slo := 171798691839, shi := 171798691839,
  js := [(1, 385229698374), (2, 58072168386), (3, 8221546750), (4, 941491134), (5, 102631110), (6, 8825290), (7, 713670), (8, 37305), (9, 1860)],
  Y := -1452032620480, P := 0, Q := 67895612928 }

def case_247_19_d166_1 : LP := {
  n := 247, M := 274877906944, xs := fullXs 247 166,
  slo := 120259084287, shi := 146028888063,
  js := [(1, 3044832846), (2, 448319044), (3, 63140620), (4, 7232736), (5, 792040), (6, 68260), (7, 5580), (8, 295), (9, 15)],
  Y := -11810411158, P := 726156288, Q := 0 }

def case_247_19_d166_2 : LP := {
  n := 247, M := 274877906944, xs := evenXs 247 166,
  slo := 274877906943, shi := 274877906943,
  js := [(1, 65284667222), (2, 9897128300), (3, 1410587676), (4, 161412000), (5, 17642520), (6, 1503340), (7, 121660), (8, 6265), (9, 315)],
  Y := -257042694026, P := 0, Q := 0 }

def case_247_19_d166_3 : LP := {
  n := 247, M := 274877906944, xs := fullXs 247 166,
  slo := 68719476735, shi := 68719476735,
  js := [(1, 3044832846), (2, 448319044), (3, 63140620), (4, 7232736), (5, 792040), (6, 68260), (7, 5580), (8, 295), (9, 15)],
  Y := -11810411158, P := 726156288, Q := 0 }

def cases_247_19_d166 : List LP := [case_247_19_d166_0, case_247_19_d166_1, case_247_19_d166_2, case_247_19_d166_3]

theorem cell_247_19_d166 : cellOK 247 19 166 cases_247_19_d166 = true := by
  decide +kernel

theorem noCode_247_19_d166 : ∀ h, 19 - 247 / 2 ≤ h → h ≤ 19 → ∀ A, ¬ DelsarteH 247 19 166 h A :=
  cellOK_semantic 247 19 166 cases_247_19_d166 cell_247_19_d166

/-! Cell [247,20]_4: live d_UB = 165, certified d_UB <= 164 (N1 unconditional). -/
def case_247_20_d165_0 : LP := {
  n := 247, M := 1099511627776, xs := fullXs 247 165,
  slo := 481036337151, shi := 687194767359,
  js := [(1, 112547700238), (2, 15754155104), (3, 2642742000), (4, 287454604), (5, 36435140), (6, 2982480), (7, 288960), (8, 14175), (9, 945)],
  Y := -185164013346, P := 0, Q := 0 }

def case_247_20_d165_1 : LP := {
  n := 247, M := 1099511627776, xs := evenXs 247 165,
  slo := 1099511627775, shi := 1099511627775,
  js := [(1, 65284667222), (2, 9897128300), (3, 1410587676), (4, 161412000), (5, 17642520), (6, 1503340), (7, 121660), (8, 6265), (9, 315)],
  Y := -257042694026, P := 0, Q := 0 }

def case_247_20_d165_2 : LP := {
  n := 247, M := 1099511627776, xs := fullXs 247 165,
  slo := 274877906943, shi := 274877906943,
  js := [(1, 12635596804898), (2, 1790790666232), (3, 301445813716), (4, 32848550768), (5, 4149388600), (6, 340051000), (7, 32767700), (8, 1601670), (9, 105945)],
  Y := -22493376990604, P := 4277423614464, Q := 0 }

def cases_247_20_d165 : List LP := [case_247_20_d165_0, case_247_20_d165_1, case_247_20_d165_2]

theorem cell_247_20_d165 : cellOK 247 20 165 cases_247_20_d165 = true := by
  decide +kernel

theorem noCode_247_20_d165 : ∀ h, 20 - 247 / 2 ≤ h → h ≤ 20 → ∀ A, ¬ DelsarteH 247 20 165 h A :=
  cellOK_semantic 247 20 165 cases_247_20_d165 cell_247_20_d165

/-! Cell [248,8]_4: live d_UB = 180, certified d_UB <= 179 (N1 unconditional). -/
def case_248_8_d180_0 : LP := {
  n := 248, M := 65536, xs := fullXs 248 180,
  slo := 28671, shi := 40959,
  js := [(1, 2101), (2, 108), (3, 7)],
  Y := -8816, P := 1040, Q := 0 }

def case_248_8_d180_1 : LP := {
  n := 248, M := 65536, xs := evenXs 248 180,
  slo := 65535, shi := 65535,
  js := [(1, 859), (2, 38), (3, 3)],
  Y := -3432, P := 0, Q := 0 }

def case_248_8_d180_2 : LP := {
  n := 248, M := 65536, xs := fullXs 248 180,
  slo := 16383, shi := 16383,
  js := [(1, 1023), (2, 50), (3, 3)],
  Y := -7032, P := 6240, Q := 0 }

def cases_248_8_d180 : List LP := [case_248_8_d180_0, case_248_8_d180_1, case_248_8_d180_2]

theorem cell_248_8_d180 : cellOK 248 8 180 cases_248_8_d180 = true := by
  decide +kernel

theorem noCode_248_8_d180 : ∀ h, 8 - 248 / 2 ≤ h → h ≤ 8 → ∀ A, ¬ DelsarteH 248 8 180 h A :=
  cellOK_semantic 248 8 180 cases_248_8_d180 cell_248_8_d180

/-! Cell [249,9]_4: live d_UB = 180, certified d_UB <= 179 (N1 unconditional). -/
def case_249_9_d180_0 : LP := {
  n := 249, M := 262144, xs := fullXs 249 180,
  slo := 114687, shi := 163839,
  js := [(1, 1840), (2, 87), (3, 7)],
  Y := -3296, P := 1040, Q := 0 }

def case_249_9_d180_1 : LP := {
  n := 249, M := 262144, xs := evenXs 249 180,
  slo := 262143, shi := 262143,
  js := [(1, 772), (2, 29), (3, 3)],
  Y := -1116, P := 0, Q := 0 }

def case_249_9_d180_2 : LP := {
  n := 249, M := 262144, xs := fullXs 249 180,
  slo := 65535, shi := 65535,
  js := [(1, 900), (2, 41), (3, 3)],
  Y := -4332, P := 6240, Q := 0 }

def cases_249_9_d180 : List LP := [case_249_9_d180_0, case_249_9_d180_1, case_249_9_d180_2]

theorem cell_249_9_d180 : cellOK 249 9 180 cases_249_9_d180 = true := by
  decide +kernel

theorem noCode_249_9_d180 : ∀ h, 9 - 249 / 2 ≤ h → h ≤ 9 → ∀ A, ¬ DelsarteH 249 9 180 h A :=
  cellOK_semantic 249 9 180 cases_249_9_d180 cell_249_9_d180

/-! Cell [250,7]_4: live d_UB = 184, certified d_UB <= 183 (N1 unconditional). -/
def case_250_7_d184_0 : LP := {
  n := 250, M := 16384, xs := fullXs 250 184,
  slo := 7167, shi := 10239,
  js := [(1, 652), (2, 32), (3, 1)],
  Y := -7360, P := 2720, Q := 0 }

def case_250_7_d184_1 : LP := {
  n := 250, M := 16384, xs := evenXs 250 184,
  slo := 16383, shi := 16383,
  js := [(1, 1912), (2, 100), (3, 3)],
  Y := -15700, P := 0, Q := 0 }

def case_250_7_d184_2 : LP := {
  n := 250, M := 16384, xs := fullXs 250 184,
  slo := 4095, shi := 4095,
  js := [(1, 2324), (2, 112), (3, 3)],
  Y := -23760, P := 10336, Q := 0 }

def cases_250_7_d184 : List LP := [case_250_7_d184_0, case_250_7_d184_1, case_250_7_d184_2]

theorem cell_250_7_d184 : cellOK 250 7 184 cases_250_7_d184 = true := by
  decide +kernel

theorem noCode_250_7_d184 : ∀ h, 7 - 250 / 2 ≤ h → h ≤ 7 → ∀ A, ¬ DelsarteH 250 7 184 h A :=
  cellOK_semantic 250 7 184 cases_250_7_d184 cell_250_7_d184

/-! Cell [250,10]_4: live d_UB = 180, certified d_UB <= 179 (N1 unconditional). -/
def case_250_10_d180_0 : LP := {
  n := 250, M := 1048576, xs := fullXs 250 180,
  slo := 458751, shi := 655359,
  js := [(1, 4290992), (2, 235032), (3, 18545), (4, 261)],
  Y := -7437850, P := 2173600, Q := 0 }

def case_250_10_d180_1 : LP := {
  n := 250, M := 1048576, xs := evenXs 250 180,
  slo := 1048575, shi := 1048575,
  js := [(1, 16112), (2, 728), (3, 69), (4, 1)],
  Y := -23250, P := 0, Q := 0 }

def case_250_10_d180_2 : LP := {
  n := 250, M := 1048576, xs := fullXs 250 180,
  slo := 262143, shi := 262143,
  js := [(1, 58826088), (2, 3082672), (3, 222501), (4, 3093)],
  Y := -279018450, P := 449935200, Q := 0 }

def cases_250_10_d180 : List LP := [case_250_10_d180_0, case_250_10_d180_1, case_250_10_d180_2]

theorem cell_250_10_d180 : cellOK 250 10 180 cases_250_10_d180 = true := by
  decide +kernel

theorem noCode_250_10_d180 : ∀ h, 10 - 250 / 2 ≤ h → h ≤ 10 → ∀ A, ¬ DelsarteH 250 10 180 h A :=
  cellOK_semantic 250 10 180 cases_250_10_d180 cell_250_10_d180

/-! Cell [251,11]_4: live d_UB = 179, certified d_UB <= 178 (N1 unconditional). -/
def case_251_11_d179_0 : LP := {
  n := 251, M := 4194304, xs := fullXs 251 179,
  slo := 1835007, shi := 2621439,
  js := [(1, 548718), (2, 49300), (3, 3468), (4, 171), (5, 5)],
  Y := -3252690, P := 0, Q := 0 }

def case_251_11_d179_1 : LP := {
  n := 251, M := 4194304, xs := evenXs 251 179,
  slo := 4194303, shi := 4194303,
  js := [(1, 4546478), (2, 322720), (3, 23064), (4, 909), (5, 15)],
  Y := -22013826, P := 0, Q := 0 }

def case_251_11_d179_2 : LP := {
  n := 251, M := 4194304, xs := fullXs 251 179,
  slo := 1048575, shi := 1048575,
  js := [(1, 8048734), (2, 708152), (3, 50320), (4, 2531), (5, 75)],
  Y := -49991094, P := 2050880, Q := 0 }

def cases_251_11_d179 : List LP := [case_251_11_d179_0, case_251_11_d179_1, case_251_11_d179_2]

theorem cell_251_11_d179 : cellOK 251 11 179 cases_251_11_d179 = true := by
  decide +kernel

theorem noCode_251_11_d179 : ∀ h, 11 - 251 / 2 ≤ h → h ≤ 11 → ∀ A, ¬ DelsarteH 251 11 179 h A :=
  cellOK_semantic 251 11 179 cases_251_11_d179 cell_251_11_d179

/-! Cell [251,12]_4: live d_UB = 177, certified d_UB <= 176 (N1 unconditional). -/
def case_251_12_d177_0 : LP := {
  n := 251, M := 16777216, xs := fullXs 251 177,
  slo := 7340031, shi := 10485759,
  js := [(1, 592126), (2, 50416), (3, 4968), (4, 243), (5, 15)],
  Y := -2472622, P := 0, Q := 210496 }

def case_251_12_d177_1 : LP := {
  n := 251, M := 16777216, xs := evenXs 251 177,
  slo := 16777215, shi := 16777215,
  js := [(1, 920382), (2, 86512), (3, 6888), (4, 357), (5, 15)],
  Y := -5206914, P := 0, Q := 0 }

def case_251_12_d177_2 : LP := {
  n := 251, M := 16777216, xs := fullXs 251 177,
  slo := 4194303, shi := 4194303,
  js := [(1, 199350), (2, 17436), (3, 1716), (4, 83), (5, 5)],
  Y := -765450, P := 0, Q := 0 }

def cases_251_12_d177 : List LP := [case_251_12_d177_0, case_251_12_d177_1, case_251_12_d177_2]

theorem cell_251_12_d177 : cellOK 251 12 177 cases_251_12_d177 = true := by
  decide +kernel

theorem noCode_251_12_d177 : ∀ h, 12 - 251 / 2 ≤ h → h ≤ 12 → ∀ A, ¬ DelsarteH 251 12 177 h A :=
  cellOK_semantic 251 12 177 cases_251_12_d177 cell_251_12_d177

/-! Cell [251,19]_4: live d_UB = 169, certified d_UB <= 168 (N1 unconditional). -/
def case_251_19_d169_0 : LP := {
  n := 251, M := 274877906944, xs := fullXs 251 169,
  slo := 120259084287, shi := 171798691839,
  js := [(1, 10310370507), (2, 1500345420), (3, 208367412), (4, 23466645), (5, 2533895), (6, 214770), (7, 17310), (8, 895), (9, 45)],
  Y := -41728435929, P := 0, Q := 0 }

def case_251_19_d169_1 : LP := {
  n := 251, M := 274877906944, xs := evenXs 251 169,
  slo := 274877906943, shi := 274877906943,
  js := [(1, 28300196163), (2, 3983794500), (3, 523219260), (4, 57058941), (5, 5588355), (6, 457390), (7, 30610), (8, 1555), (9, 45)],
  Y := -118578027261, P := 0, Q := 0 }

def case_251_19_d169_2 : LP := {
  n := 251, M := 274877906944, xs := fullXs 251 169,
  slo := 68719476735, shi := 68719476735,
  js := [(1, 2295958811427), (2, 338898493584), (3, 46831532772), (4, 5325750818), (5, 565935215), (6, 48581440), (7, 3810710), (8, 200090), (9, 9525)],
  Y := -9140826655422, P := 390476579328, Q := 0 }

def cases_251_19_d169 : List LP := [case_251_19_d169_0, case_251_19_d169_1, case_251_19_d169_2]

theorem cell_251_19_d169 : cellOK 251 19 169 cases_251_19_d169 = true := by
  decide +kernel

theorem noCode_251_19_d169 : ∀ h, 19 - 251 / 2 ≤ h → h ≤ 19 → ∀ A, ¬ DelsarteH 251 19 169 h A :=
  cellOK_semantic 251 19 169 cases_251_19_d169 cell_251_19_d169

/-! Cell [251,20]_4: live d_UB = 168, certified d_UB <= 167 (N1 unconditional). -/
def case_251_20_d168_0 : LP := {
  n := 251, M := 1099511627776, xs := fullXs 251 168,
  slo := 481036337151, shi := 687194767359,
  js := [(1, 6183282891), (2, 875580732), (3, 138799092), (4, 15367225), (5, 1855175), (6, 154650), (7, 14270), (8, 715), (9, 45)],
  Y := -12868216749, P := 0, Q := 0 }

def case_251_20_d168_1 : LP := {
  n := 251, M := 1099511627776, xs := evenXs 251 168,
  slo := 1099511627775, shi := 1099511627775,
  js := [(1, 43523786325), (2, 6245783996), (3, 1006220196), (4, 110921955), (5, 13472085), (6, 1108050), (7, 102270), (8, 5005), (9, 315)],
  Y := -106515461475, P := 0, Q := 0 }

def case_251_20_d168_2 : LP := {
  n := 251, M := 1099511627776, xs := fullXs 251 168,
  slo := 274877906943, shi := 274877906943,
  js := [(1, 2049054417), (2, 285015892), (3, 45009476), (4, 4974541), (5, 603145), (6, 50230), (7, 4670), (8, 235), (9, 15)],
  Y := -4679568117, P := 726156288, Q := 0 }

def cases_251_20_d168 : List LP := [case_251_20_d168_0, case_251_20_d168_1, case_251_20_d168_2]

theorem cell_251_20_d168 : cellOK 251 20 168 cases_251_20_d168 = true := by
  decide +kernel

theorem noCode_251_20_d168 : ∀ h, 20 - 251 / 2 ≤ h → h ≤ 20 → ∀ A, ¬ DelsarteH 251 20 168 h A :=
  cellOK_semantic 251 20 168 cases_251_20_d168 cell_251_20_d168

/-! Cell [252,8]_4: live d_UB = 183, certified d_UB <= 182 (N1 unconditional). -/
def case_252_8_d183_0 : LP := {
  n := 252, M := 65536, xs := fullXs 252 183,
  slo := 28671, shi := 40959,
  js := [(1, 2143), (2, 108), (3, 7)],
  Y := -9408, P := 0, Q := 1040 }

def case_252_8_d183_1 : LP := {
  n := 252, M := 65536, xs := evenXs 252 183,
  slo := 65535, shi := 65535,
  js := [(1, 395), (2, 22), (3, 1)],
  Y := -2532, P := 0, Q := 0 }

def case_252_8_d183_2 : LP := {
  n := 252, M := 65536, xs := fullXs 252 183,
  slo := 16383, shi := 16383,
  js := [(1, 2143), (2, 108), (3, 7)],
  Y := -9408, P := 0, Q := 1040 }

def cases_252_8_d183 : List LP := [case_252_8_d183_0, case_252_8_d183_1, case_252_8_d183_2]

theorem cell_252_8_d183 : cellOK 252 8 183 cases_252_8_d183 = true := by
  decide +kernel

theorem noCode_252_8_d183 : ∀ h, 8 - 252 / 2 ≤ h → h ≤ 8 → ∀ A, ¬ DelsarteH 252 8 183 h A :=
  cellOK_semantic 252 8 183 cases_252_8_d183 cell_252_8_d183

/-! Cell [252,11]_4: live d_UB = 180, certified d_UB <= 179 (N1 unconditional). -/
def case_252_11_d180_0 : LP := {
  n := 252, M := 4194304, xs := fullXs 252 180,
  slo := 1835007, shi := 2621439,
  js := [(1, 673254), (2, 58352), (3, 4020), (4, 192), (5, 5)],
  Y := -3957408, P := 0, Q := 0 }

def case_252_11_d180_1 : LP := {
  n := 252, M := 4194304, xs := evenXs 252 180,
  slo := 4194303, shi := 4194303,
  js := [(1, 2006918), (2, 169432), (3, 11832), (4, 576), (5, 15)],
  Y := -12159504, P := 0, Q := 0 }

def case_252_11_d180_2 : LP := {
  n := 252, M := 4194304, xs := fullXs 252 180,
  slo := 1048575, shi := 1048575,
  js := [(1, 2734338), (2, 219124), (3, 14196), (4, 636), (5, 15)],
  Y := -20914596, P := 25534080, Q := 0 }

def cases_252_11_d180 : List LP := [case_252_11_d180_0, case_252_11_d180_1, case_252_11_d180_2]

theorem cell_252_11_d180 : cellOK 252 11 180 cases_252_11_d180 = true := by
  decide +kernel

theorem noCode_252_11_d180 : ∀ h, 11 - 252 / 2 ≤ h → h ≤ 11 → ∀ A, ¬ DelsarteH 252 11 180 h A :=
  cellOK_semantic 252 11 180 cases_252_11_d180 cell_252_11_d180

/-! Cell [252,12]_4: live d_UB = 178, certified d_UB <= 177 (N1 unconditional). -/
def case_252_12_d178_0 : LP := {
  n := 252, M := 16777216, xs := fullXs 252 178,
  slo := 7340031, shi := 10485759,
  js := [(1, 684650), (2, 62720), (3, 5604), (4, 288), (5, 15)],
  Y := -2989280, P := 0, Q := 0 }

def case_252_12_d178_1 : LP := {
  n := 252, M := 16777216, xs := evenXs 252 178,
  slo := 16777215, shi := 16777215,
  js := [(1, 714414), (2, 68656), (3, 5952), (4, 312), (5, 15)],
  Y := -3063672, P := 0, Q := 0 }

def case_252_12_d178_2 : LP := {
  n := 252, M := 16777216, xs := fullXs 252 178,
  slo := 4194303, shi := 4194303,
  js := [(1, 132428), (2, 11614), (3, 1062), (4, 54), (5, 3)],
  Y := -630882, P := 45760, Q := 0 }

def cases_252_12_d178 : List LP := [case_252_12_d178_0, case_252_12_d178_1, case_252_12_d178_2]

theorem cell_252_12_d178 : cellOK 252 12 178 cases_252_12_d178 = true := by
  decide +kernel

theorem noCode_252_12_d178 : ∀ h, 12 - 252 / 2 ≤ h → h ≤ 12 → ∀ A, ¬ DelsarteH 252 12 178 h A :=
  cellOK_semantic 252 12 178 cases_252_12_d178 cell_252_12_d178

/-! Cell [252,13]_4: live d_UB = 177, certified d_UB <= 176 (N1 unconditional). -/
def case_252_13_d177_0 : LP := {
  n := 252, M := 67108864, xs := fullXs 252 177,
  slo := 29360127, shi := 41943039,
  js := [(1, 160650), (2, 12900), (3, 1512), (4, 68), (5, 5)],
  Y := -283500, P := 0, Q := 0 }

def case_252_13_d177_1 : LP := {
  n := 252, M := 67108864, xs := evenXs 252 177,
  slo := 67108863, shi := 67108863,
  js := [(1, 714414), (2, 68656), (3, 5952), (4, 312), (5, 15)],
  Y := -3063672, P := 0, Q := 0 }

def case_252_13_d177_2 : LP := {
  n := 252, M := 67108864, xs := fullXs 252 177,
  slo := 16777215, shi := 16777215,
  js := [(1, 160650), (2, 12900), (3, 1512), (4, 68), (5, 5)],
  Y := -283500, P := 0, Q := 0 }

def cases_252_13_d177 : List LP := [case_252_13_d177_0, case_252_13_d177_1, case_252_13_d177_2]

theorem cell_252_13_d177 : cellOK 252 13 177 cases_252_13_d177 = true := by
  decide +kernel

theorem noCode_252_13_d177 : ∀ h, 13 - 252 / 2 ≤ h → h ≤ 13 → ∀ A, ¬ DelsarteH 252 13 177 h A :=
  cellOK_semantic 252 13 177 cases_252_13_d177 cell_252_13_d177

/-! Cell [252,16]_4: live d_UB = 173, certified d_UB <= 172 (N1 unconditional). -/
def case_252_16_d173_0 : LP := {
  n := 252, M := 4294967296, xs := fullXs 252 173,
  slo := 1879048191, shi := 2684354559,
  js := [(1, 310533002), (2, 36749276), (3, 4669330), (4, 393496), (5, 35425), (6, 1770), (7, 105)],
  Y := -940700504, P := 0, Q := 0 }

def case_252_16_d173_1 : LP := {
  n := 252, M := 4294967296, xs := evenXs 252 173,
  slo := 4294967295, shi := 4294967295,
  js := [(1, 512161338), (2, 62090860), (3, 6750354), (4, 581880), (5, 45305), (6, 2370), (7, 105)],
  Y := -2471918904, P := 0, Q := 0 }

def case_252_16_d173_2 : LP := {
  n := 252, M := 4294967296, xs := fullXs 252 173,
  slo := 1073741823, shi := 1073741823,
  js := [(1, 3730495748), (2, 415953402), (3, 53425426), (4, 4451468), (5, 412080), (6, 20515), (7, 1295)],
  Y := -12392207644, P := 2139481344, Q := 0 }

def cases_252_16_d173 : List LP := [case_252_16_d173_0, case_252_16_d173_1, case_252_16_d173_2]

theorem cell_252_16_d173 : cellOK 252 16 173 cases_252_16_d173 = true := by
  decide +kernel

theorem noCode_252_16_d173 : ∀ h, 16 - 252 / 2 ≤ h → h ≤ 16 → ∀ A, ¬ DelsarteH 252 16 173 h A :=
  cellOK_semantic 252 16 173 cases_252_16_d173 cell_252_16_d173

/-! Cell [252,19]_4: live d_UB = 170, certified d_UB <= 169 (N1 unconditional). -/
def case_252_19_d170_0 : LP := {
  n := 252, M := 274877906944, xs := fullXs 252 170,
  slo := 120259084287, shi := 171798691839,
  js := [(1, 30477196599), (2, 4460705592), (3, 595798764), (4, 67414104), (5, 6992495), (6, 595660), (7, 45290), (8, 2380), (9, 105)],
  Y := -129239700828, P := 0, Q := 0 }

def case_252_19_d170_1 : LP := {
  n := 252, M := 274877906944, xs := evenXs 252 170,
  slo := 274877906943, shi := 274877906943,
  js := [(1, 14319522603), (2, 2157235272), (3, 288021780), (4, 32823672), (5, 3359415), (6, 285540), (7, 21070), (8, 1100), (9, 45)],
  Y := -61120386684, P := 0, Q := 0 }

def case_252_19_d170_2 : LP := {
  n := 252, M := 274877906944, xs := fullXs 252 170,
  slo := 68719476735, shi := 68719476735,
  js := [(1, 8837284982973), (2, 1268579827956), (3, 169742730432), (4, 19162677132), (5, 2000393155), (6, 170594330), (7, 13149220), (8, 694190), (9, 31815)],
  Y := -39428494408422, P := 1822224036864, Q := 0 }

def cases_252_19_d170 : List LP := [case_252_19_d170_0, case_252_19_d170_1, case_252_19_d170_2]

theorem cell_252_19_d170 : cellOK 252 19 170 cases_252_19_d170 = true := by
  decide +kernel

theorem noCode_252_19_d170 : ∀ h, 19 - 252 / 2 ≤ h → h ≤ 19 → ∀ A, ¬ DelsarteH 252 19 170 h A :=
  cellOK_semantic 252 19 170 cases_252_19_d170 cell_252_19_d170

/-! Cell [252,20]_4: live d_UB = 169, certified d_UB <= 168 (N1 unconditional). -/
def case_252_20_d169_0 : LP := {
  n := 252, M := 1099511627776, xs := fullXs 252 169,
  slo := 481036337151, shi := 687194767359,
  js := [(1, 7215054795), (2, 1031771904), (3, 156191172), (4, 17392080), (5, 2024855), (6, 169680), (7, 15030), (8, 760), (9, 45)],
  Y := -20083271544, P := 0, Q := 0 }

def case_252_20_d169_1 : LP := {
  n := 252, M := 1099511627776, xs := evenXs 252 169,
  slo := 1099511627775, shi := 1099511627775,
  js := [(1, 14319522603), (2, 2157235272), (3, 288021780), (4, 32823672), (5, 3359415), (6, 285540), (7, 21070), (8, 1100), (9, 45)],
  Y := -61120386684, P := 0, Q := 0 }

def case_252_20_d169_2 : LP := {
  n := 252, M := 1099511627776, xs := fullXs 252 169,
  slo := 274877906943, shi := 274877906943,
  js := [(1, 7215054795), (2, 1031771904), (3, 156191172), (4, 17392080), (5, 2024855), (6, 169680), (7, 15030), (8, 760), (9, 45)],
  Y := -20083271544, P := 0, Q := 0 }

def cases_252_20_d169 : List LP := [case_252_20_d169_0, case_252_20_d169_1, case_252_20_d169_2]

theorem cell_252_20_d169 : cellOK 252 20 169 cases_252_20_d169 = true := by
  decide +kernel

theorem noCode_252_20_d169 : ∀ h, 20 - 252 / 2 ≤ h → h ≤ 20 → ∀ A, ¬ DelsarteH 252 20 169 h A :=
  cellOK_semantic 252 20 169 cases_252_20_d169 cell_252_20_d169

/-! Cell [253,8]_4: live d_UB = 184, certified d_UB <= 183 (N1 unconditional). -/
def case_253_8_d184_0 : LP := {
  n := 253, M := 65536, xs := fullXs 253 184,
  slo := 28671, shi := 40959,
  js := [(1, 2258), (2, 115), (3, 7)],
  Y := -11666, P := 1040, Q := 0 }

def case_253_8_d184_1 : LP := {
  n := 253, M := 65536, xs := evenXs 253 184,
  slo := 65535, shi := 65535,
  js := [(1, 918), (2, 41), (3, 3)],
  Y := -4554, P := 0, Q := 0 }

def case_253_8_d184_2 : LP := {
  n := 253, M := 65536, xs := fullXs 253 184,
  slo := 16383, shi := 16383,
  js := [(1, 1094), (2, 53), (3, 3)],
  Y := -8402, P := 6240, Q := 0 }

def cases_253_8_d184 : List LP := [case_253_8_d184_0, case_253_8_d184_1, case_253_8_d184_2]

theorem cell_253_8_d184 : cellOK 253 8 184 cases_253_8_d184 = true := by
  decide +kernel

theorem noCode_253_8_d184 : ∀ h, 8 - 253 / 2 ≤ h → h ≤ 8 → ∀ A, ¬ DelsarteH 253 8 184 h A :=
  cellOK_semantic 253 8 184 cases_253_8_d184 cell_253_8_d184

/-! Cell [253,9]_4: live d_UB = 183, certified d_UB <= 182 (N1 unconditional). -/
def case_253_9_d183_0 : LP := {
  n := 253, M := 262144, xs := fullXs 253 183,
  slo := 114687, shi := 163839,
  js := [(1, 1882), (2, 87), (3, 7)],
  Y := -3762, P := 0, Q := 1040 }

def case_253_9_d183_1 : LP := {
  n := 253, M := 262144, xs := evenXs 253 183,
  slo := 262143, shi := 262143,
  js := [(1, 918), (2, 41), (3, 3)],
  Y := -4554, P := 0, Q := 0 }

def case_253_9_d183_2 : LP := {
  n := 253, M := 262144, xs := fullXs 253 183,
  slo := 65535, shi := 65535,
  js := [(1, 266), (2, 11), (3, 1)],
  Y := -406, P := 0, Q := 0 }

def cases_253_9_d183 : List LP := [case_253_9_d183_0, case_253_9_d183_1, case_253_9_d183_2]

theorem cell_253_9_d183 : cellOK 253 9 183 cases_253_9_d183 = true := by
  decide +kernel

theorem noCode_253_9_d183 : ∀ h, 9 - 253 / 2 ≤ h → h ≤ 9 → ∀ A, ¬ DelsarteH 253 9 183 h A :=
  cellOK_semantic 253 9 183 cases_253_9_d183 cell_253_9_d183

/-! Cell [253,11]_4: live d_UB = 181, certified d_UB <= 180 (N1 unconditional). -/
def case_253_11_d181_0 : LP := {
  n := 253, M := 4194304, xs := fullXs 253 181,
  slo := 1835007, shi := 2621439,
  js := [(1, 864991), (2, 71449), (3, 4865), (4, 221), (5, 5)],
  Y := -4876903, P := 0, Q := 0 }

def case_253_11_d181_1 : LP := {
  n := 253, M := 4194304, xs := evenXs 253 181,
  slo := 4194303, shi := 4194303,
  js := [(1, 3636647), (2, 214865), (3, 16469), (4, 473), (5, 5)],
  Y := -13917491, P := 0, Q := 0 }

def case_253_11_d181_2 : LP := {
  n := 253, M := 4194304, xs := fullXs 253 181,
  slo := 1048575, shi := 1048575,
  js := [(1, 6626768), (2, 535235), (3, 36988), (4, 1723), (5, 40)],
  Y := -39499817, P := 1825824, Q := 0 }

def cases_253_11_d181 : List LP := [case_253_11_d181_0, case_253_11_d181_1, case_253_11_d181_2]

theorem cell_253_11_d181 : cellOK 253 11 181 cases_253_11_d181 = true := by
  decide +kernel

theorem noCode_253_11_d181 : ∀ h, 11 - 253 / 2 ≤ h → h ≤ 11 → ∀ A, ¬ DelsarteH 253 11 181 h A :=
  cellOK_semantic 253 11 181 cases_253_11_d181 cell_253_11_d181

/-! Cell [253,12]_4: live d_UB = 179, certified d_UB <= 178 (N1 unconditional). -/
def case_253_12_d179_0 : LP := {
  n := 253, M := 16777216, xs := fullXs 253 179,
  slo := 7340031, shi := 10485759,
  js := [(1, 753277), (2, 68627), (3, 5907), (4, 303), (5, 15)],
  Y := -3742557, P := 0, Q := 0 }

def case_253_12_d179_1 : LP := {
  n := 253, M := 16777216, xs := evenXs 253 179,
  slo := 16777215, shi := 16777215,
  js := [(1, 83451), (2, 7605), (3, 561), (4, 29), (5, 1)],
  Y := -505503, P := 0, Q := 0 }

def case_253_12_d179_2 : LP := {
  n := 253, M := 16777216, xs := fullXs 253 179,
  slo := 4194303, shi := 4194303,
  js := [(1, 753277), (2, 68627), (3, 5907), (4, 303), (5, 15)],
  Y := -3742557, P := 0, Q := 0 }

def cases_253_12_d179 : List LP := [case_253_12_d179_0, case_253_12_d179_1, case_253_12_d179_2]

theorem cell_253_12_d179 : cellOK 253 12 179 cases_253_12_d179 = true := by
  decide +kernel

theorem noCode_253_12_d179 : ∀ h, 12 - 253 / 2 ≤ h → h ≤ 12 → ∀ A, ¬ DelsarteH 253 12 179 h A :=
  cellOK_semantic 253 12 179 cases_253_12_d179 cell_253_12_d179

/-! Cell [253,13]_4: live d_UB = 178, certified d_UB <= 177 (N1 unconditional). -/
def case_253_13_d178_0 : LP := {
  n := 253, M := 67108864, xs := fullXs 253 178,
  slo := 29360127, shi := 41943039,
  js := [(1, 175135), (2, 14485), (3, 1585), (4, 73), (5, 5)],
  Y := -458635, P := 0, Q := 0 }

def case_253_13_d178_1 : LP := {
  n := 253, M := 67108864, xs := evenXs 253 178,
  slo := 67108863, shi := 67108863,
  js := [(1, 175015), (2, 14593), (3, 1621), (4, 73), (5, 5)],
  Y := -467587, P := 0, Q := 0 }

def case_253_13_d178_2 : LP := {
  n := 253, M := 67108864, xs := fullXs 253 178,
  slo := 16777215, shi := 16777215,
  js := [(1, 522125), (2, 41881), (3, 4587), (4, 213), (5, 15)],
  Y := -1554015, P := 210496, Q := 0 }

def cases_253_13_d178 : List LP := [case_253_13_d178_0, case_253_13_d178_1, case_253_13_d178_2]

theorem cell_253_13_d178 : cellOK 253 13 178 cases_253_13_d178 = true := by
  decide +kernel

theorem noCode_253_13_d178 : ∀ h, 13 - 253 / 2 ≤ h → h ≤ 13 → ∀ A, ¬ DelsarteH 253 13 178 h A :=
  cellOK_semantic 253 13 178 cases_253_13_d178 cell_253_13_d178

/-! Cell [253,14]_4: live d_UB = 177, certified d_UB <= 176 (N1 unconditional). -/
def case_253_14_d177_0 : LP := {
  n := 253, M := 268435456, xs := fullXs 253 177,
  slo := 117440511, shi := 167772159,
  js := [(1, 4076730), (2, 355920), (3, 41670), (4, 2298), (5, 158), (6, 3)],
  Y := -7172550, P := 0, Q := 0 }

def case_253_14_d177_1 : LP := {
  n := 253, M := 268435456, xs := evenXs 253 177,
  slo := 268435455, shi := 268435455,
  js := [(1, 175015), (2, 14593), (3, 1621), (4, 73), (5, 5)],
  Y := -467587, P := 0, Q := 0 }

def case_253_14_d177_2 : LP := {
  n := 253, M := 268435456, xs := fullXs 253 177,
  slo := 67108863, shi := 67108863,
  js := [(1, 4076730), (2, 355920), (3, 41670), (4, 2298), (5, 158), (6, 3)],
  Y := -7172550, P := 0, Q := 0 }

def cases_253_14_d177 : List LP := [case_253_14_d177_0, case_253_14_d177_1, case_253_14_d177_2]

theorem cell_253_14_d177 : cellOK 253 14 177 cases_253_14_d177 = true := by
  decide +kernel

theorem noCode_253_14_d177 : ∀ h, 14 - 253 / 2 ≤ h → h ≤ 14 → ∀ A, ¬ DelsarteH 253 14 177 h A :=
  cellOK_semantic 253 14 177 cases_253_14_d177 cell_253_14_d177

/-! Cell [253,16]_4: live d_UB = 174, certified d_UB <= 173 (N1 unconditional). -/
def case_253_16_d174_0 : LP := {
  n := 253, M := 4294967296, xs := fullXs 253 174,
  slo := 1879048191, shi := 2684354559,
  js := [(1, 352382404), (2, 41849402), (3, 5100126), (4, 430796), (5, 37300), (6, 1875), (7, 105)],
  Y := -1293082908, P := 0, Q := 0 }

def case_253_16_d174_1 : LP := {
  n := 253, M := 4294967296, xs := evenXs 253 174,
  slo := 4294967295, shi := 4294967295,
  js := [(1, 115090172), (2, 13141878), (3, 1593242), (4, 135524), (5, 11820), (6, 605), (7, 35)],
  Y := -452789684, P := 0, Q := 0 }

def case_253_16_d174_2 : LP := {
  n := 253, M := 4294967296, xs := fullXs 253 174,
  slo := 1073741823, shi := 1073741823,
  js := [(1, 12637927876), (2, 1548693974), (3, 187189026), (4, 15908252), (5, 1356100), (6, 68385), (7, 3675)],
  Y := -47240902716, P := 2962358784, Q := 0 }

def cases_253_16_d174 : List LP := [case_253_16_d174_0, case_253_16_d174_1, case_253_16_d174_2]

theorem cell_253_16_d174 : cellOK 253 16 174 cases_253_16_d174 = true := by
  decide +kernel

theorem noCode_253_16_d174 : ∀ h, 16 - 253 / 2 ≤ h → h ≤ 16 → ∀ A, ¬ DelsarteH 253 16 174 h A :=
  cellOK_semantic 253 16 174 cases_253_16_d174 cell_253_16_d174

/-! Cell [253,17]_4: live d_UB = 173, certified d_UB <= 172 (N1 unconditional). -/
def case_253_17_d173_0 : LP := {
  n := 253, M := 17179869184, xs := fullXs 253 173,
  slo := 7516192767, shi := 10737418239,
  js := [(1, 234200612), (2, 25444130), (3, 3768382), (4, 300316), (5, 31060), (6, 1455), (7, 105)],
  Y := -238098668, P := 0, Q := 0 }

def case_253_17_d173_1 : LP := {
  n := 253, M := 17179869184, xs := evenXs 253 173,
  slo := 17179869183, shi := 17179869183,
  js := [(1, 115090172), (2, 13141878), (3, 1593242), (4, 135524), (5, 11820), (6, 605), (7, 35)],
  Y := -452789684, P := 0, Q := 0 }

def case_253_17_d173_2 : LP := {
  n := 253, M := 17179869184, xs := fullXs 253 173,
  slo := 4294967295, shi := 4294967295,
  js := [(1, 8611641124), (2, 876243322), (3, 132793478), (4, 10364348), (5, 1104500), (6, 50715), (7, 3885)],
  Y := -10422362284, P := 3348753408, Q := 0 }

def cases_253_17_d173 : List LP := [case_253_17_d173_0, case_253_17_d173_1, case_253_17_d173_2]

theorem cell_253_17_d173 : cellOK 253 17 173 cases_253_17_d173 = true := by
  decide +kernel

theorem noCode_253_17_d173 : ∀ h, 17 - 253 / 2 ≤ h → h ≤ 17 → ∀ A, ¬ DelsarteH 253 17 173 h A :=
  cellOK_semantic 253 17 173 cases_253_17_d173 cell_253_17_d173

/-! Cell [253,19]_4: live d_UB = 171, certified d_UB <= 170 (N1 unconditional). -/
def case_253_19_d171_0 : LP := {
  n := 253, M := 274877906944, xs := fullXs 253 171,
  slo := 120259084287, shi := 171798691839,
  js := [(1, 17354875537), (2, 2584123862), (3, 342222462), (4, 38559418), (5, 3847410), (6, 322515), (7, 22855), (8, 1185), (9, 45)],
  Y := -73527839637, P := 0, Q := 0 }

def case_253_19_d171_1 : LP := {
  n := 253, M := 274877906944, xs := evenXs 253 171,
  slo := 274877906943, shi := 274877906943,
  js := [(1, 34266722441), (2, 4471766798), (3, 584492942), (4, 59771858), (5, 5730962), (6, 424295), (7, 27111), (8, 1141), (9, 21)],
  Y := -115492189673, P := 0, Q := 0 }

def case_253_19_d171_2 : LP := {
  n := 253, M := 274877906944, xs := fullXs 253 171,
  slo := 68719476735, shi := 68719476735,
  js := [(1, 1103763583066563), (2, 161266353000696), (3, 21057589024038), (4, 2365525097316), (5, 237207802310), (6, 20086163220), (7, 1441593195), (8, 75640250), (9, 2879415)],
  Y := -4856921197579314, P := 206894458907136, Q := 0 }

def cases_253_19_d171 : List LP := [case_253_19_d171_0, case_253_19_d171_1, case_253_19_d171_2]

theorem cell_253_19_d171 : cellOK 253 19 171 cases_253_19_d171 = true := by
  decide +kernel

theorem noCode_253_19_d171 : ∀ h, 19 - 253 / 2 ≤ h → h ≤ 19 → ∀ A, ¬ DelsarteH 253 19 171 h A :=
  cellOK_semantic 253 19 171 cases_253_19_d171 cell_253_19_d171

/-! Cell [253,20]_4: live d_UB = 170, certified d_UB <= 169 (N1 unconditional). -/
def case_253_20_d170_0 : LP := {
  n := 253, M := 1099511627776, xs := fullXs 253 170,
  slo := 481036337151, shi := 687194767359,
  js := [(1, 8422620321), (2, 1207565526), (3, 175793622), (4, 19602450), (5, 2210370), (6, 185515), (7, 15835), (8, 805), (9, 45)],
  Y := -28505891865, P := 0, Q := 0 }

def case_253_20_d170_1 : LP := {
  n := 253, M := 1099511627776, xs := evenXs 253 170,
  slo := 1099511627775, shi := 1099511627775,
  js := [(1, 59552470215), (2, 8651070018), (3, 1273456146), (4, 141626270), (5, 16016590), (6, 1328865), (7, 113225), (8, 5635), (9, 315)],
  Y := -216969331887, P := 0, Q := 0 }

def case_253_20_d170_2 : LP := {
  n := 253, M := 1099511627776, xs := fullXs 253 170,
  slo := 274877906943, shi := 274877906943,
  js := [(1, 8422620321), (2, 1207565526), (3, 175793622), (4, 19602450), (5, 2210370), (6, 185515), (7, 15835), (8, 805), (9, 45)],
  Y := -28505891865, P := 0, Q := 0 }

def cases_253_20_d170 : List LP := [case_253_20_d170_0, case_253_20_d170_1, case_253_20_d170_2]

theorem cell_253_20_d170 : cellOK 253 20 170 cases_253_20_d170 = true := by
  decide +kernel

theorem noCode_253_20_d170 : ∀ h, 20 - 253 / 2 ≤ h → h ≤ 20 → ∀ A, ¬ DelsarteH 253 20 170 h A :=
  cellOK_semantic 253 20 170 cases_253_20_d170 cell_253_20_d170

/-! Cell [254,7]_4: live d_UB = 187, certified d_UB <= 186 (N1 unconditional). -/
def case_254_7_d187_0 : LP := {
  n := 254, M := 16384, xs := fullXs 254 187,
  slo := 7167, shi := 10239,
  js := [(1, 2342), (2, 112), (3, 3)],
  Y := -24408, P := 0, Q := 10336 }

def case_254_7_d187_1 : LP := {
  n := 254, M := 16384, xs := evenXs 254 187,
  slo := 16383, shi := 16383,
  js := [(1, 1090), (2, 48), (3, 1)],
  Y := -8680, P := 0, Q := 0 }

def case_254_7_d187_2 : LP := {
  n := 254, M := 16384, xs := fullXs 254 187,
  slo := 4095, shi := 4095,
  js := [(1, 2377), (2, 123), (3, 4)],
  Y := -22061, P := 0, Q := 680 }

def cases_254_7_d187 : List LP := [case_254_7_d187_0, case_254_7_d187_1, case_254_7_d187_2]

theorem cell_254_7_d187 : cellOK 254 7 187 cases_254_7_d187 = true := by
  decide +kernel

theorem noCode_254_7_d187 : ∀ h, 7 - 254 / 2 ≤ h → h ≤ 7 → ∀ A, ¬ DelsarteH 254 7 187 h A :=
  cellOK_semantic 254 7 187 cases_254_7_d187 cell_254_7_d187

/-! Cell [254,8]_4: live d_UB = 185, certified d_UB <= 184 (N1 unconditional). -/
def case_254_8_d185_0 : LP := {
  n := 254, M := 65536, xs := fullXs 254 185,
  slo := 28671, shi := 40959,
  js := [(1, 2380), (2, 122), (3, 7)],
  Y := -14046, P := 0, Q := 1040 }

def case_254_8_d185_1 : LP := {
  n := 254, M := 65536, xs := evenXs 254 185,
  slo := 65535, shi := 65535,
  js := [(1, 442), (2, 24), (3, 1)],
  Y := -3392, P := 0, Q := 0 }

def case_254_8_d185_2 : LP := {
  n := 254, M := 65536, xs := fullXs 254 185,
  slo := 16383, shi := 16383,
  js := [(1, 1046), (2, 56), (3, 3)],
  Y := -5600, P := 0, Q := 0 }

def cases_254_8_d185 : List LP := [case_254_8_d185_0, case_254_8_d185_1, case_254_8_d185_2]

theorem cell_254_8_d185 : cellOK 254 8 185 cases_254_8_d185 = true := by
  decide +kernel

theorem noCode_254_8_d185 : ∀ h, 8 - 254 / 2 ≤ h → h ≤ 8 → ∀ A, ¬ DelsarteH 254 8 185 h A :=
  cellOK_semantic 254 8 185 cases_254_8_d185 cell_254_8_d185

/-! Cell [254,9]_4: live d_UB = 184, certified d_UB <= 183 (N1 unconditional). -/
def case_254_9_d184_0 : LP := {
  n := 254, M := 262144, xs := fullXs 254 184,
  slo := 114687, shi := 163839,
  js := [(1, 278), (2, 12), (3, 1)],
  Y := -684, P := 0, Q := 0 }

def case_254_9_d184_1 : LP := {
  n := 254, M := 262144, xs := evenXs 254 184,
  slo := 262143, shi := 262143,
  js := [(1, 822), (2, 32), (3, 3)],
  Y := -2088, P := 0, Q := 0 }

def case_254_9_d184_2 : LP := {
  n := 254, M := 262144, xs := fullXs 254 184,
  slo := 65535, shi := 65535,
  js := [(1, 1976), (2, 94), (3, 7)],
  Y := -5738, P := 1040, Q := 0 }

def cases_254_9_d184 : List LP := [case_254_9_d184_0, case_254_9_d184_1, case_254_9_d184_2]

theorem cell_254_9_d184 : cellOK 254 9 184 cases_254_9_d184 = true := by
  decide +kernel

theorem noCode_254_9_d184 : ∀ h, 9 - 254 / 2 ≤ h → h ≤ 9 → ∀ A, ¬ DelsarteH 254 9 184 h A :=
  cellOK_semantic 254 9 184 cases_254_9_d184 cell_254_9_d184

/-! Cell [254,10]_4: live d_UB = 183, certified d_UB <= 182 (N1 unconditional). -/
def case_254_10_d183_0 : LP := {
  n := 254, M := 1048576, xs := fullXs 254 183,
  slo := 458751, shi := 655359,
  js := [(1, 5660226), (2, 303186), (3, 23851), (4, 331)],
  Y := -10984611, P := 0, Q := 2805920 }

def case_254_10_d183_1 : LP := {
  n := 254, M := 1048576, xs := evenXs 254 183,
  slo := 1048575, shi := 1048575,
  js := [(1, 822), (2, 32), (3, 3)],
  Y := -2088, P := 0, Q := 0 }

def case_254_10_d183_2 : LP := {
  n := 254, M := 1048576, xs := fullXs 254 183,
  slo := 262143, shi := 262143,
  js := [(1, 16926), (2, 826), (3, 71), (4, 1)],
  Y := -25781, P := 0, Q := 0 }

def cases_254_10_d183 : List LP := [case_254_10_d183_0, case_254_10_d183_1, case_254_10_d183_2]

theorem cell_254_10_d183 : cellOK 254 10 183 cases_254_10_d183 = true := by
  decide +kernel

theorem noCode_254_10_d183 : ∀ h, 10 - 254 / 2 ≤ h → h ≤ 10 → ∀ A, ¬ DelsarteH 254 10 183 h A :=
  cellOK_semantic 254 10 183 cases_254_10_d183 cell_254_10_d183

/-! Cell [254,11]_4: live d_UB = 182, certified d_UB <= 181 (N1 unconditional). -/
def case_254_11_d182_0 : LP := {
  n := 254, M := 4194304, xs := fullXs 254 182,
  slo := 1835007, shi := 2621439,
  js := [(1, 1151355), (2, 89724), (3, 6099), (4, 258), (5, 5)],
  Y := -6110754, P := 0, Q := 0 }

def case_254_11_d182_1 : LP := {
  n := 254, M := 4194304, xs := evenXs 254 182,
  slo := 4194303, shi := 4194303,
  js := [(1, 1202275), (2, 89068), (3, 6263), (4, 266), (5, 5)],
  Y := -6266698, P := 0, Q := 0 }

def case_254_11_d182_2 : LP := {
  n := 254, M := 4194304, xs := fullXs 254 182,
  slo := 1048575, shi := 1048575,
  js := [(1, 63395275), (2, 5070064), (3, 338349), (4, 13968), (5, 265)],
  Y := -338275104, P := 17700800, Q := 0 }

def cases_254_11_d182 : List LP := [case_254_11_d182_0, case_254_11_d182_1, case_254_11_d182_2]

theorem cell_254_11_d182 : cellOK 254 11 182 cases_254_11_d182 = true := by
  decide +kernel

theorem noCode_254_11_d182 : ∀ h, 11 - 254 / 2 ≤ h → h ≤ 11 → ∀ A, ¬ DelsarteH 254 11 182 h A :=
  cellOK_semantic 254 11 182 cases_254_11_d182 cell_254_11_d182

/-! Cell [254,12]_4: live d_UB = 180, certified d_UB <= 179 (N1 unconditional). -/
def case_254_12_d180_0 : LP := {
  n := 254, M := 16777216, xs := fullXs 254 180,
  slo := 7340031, shi := 10485759,
  js := [(1, 828129), (2, 74852), (3, 6225), (4, 318), (5, 15)],
  Y := -4570686, P := 0, Q := 0 }

def case_254_12_d180_1 : LP := {
  n := 254, M := 16777216, xs := evenXs 254 180,
  slo := 16777215, shi := 16777215,
  js := [(1, 870905), (2, 81556), (3, 6621), (4, 342), (5, 15)],
  Y := -4723926, P := 0, Q := 0 }

def case_254_12_d180_2 : LP := {
  n := 254, M := 16777216, xs := fullXs 254 180,
  slo := 4194303, shi := 4194303,
  js := [(1, 159073), (2, 13912), (3, 1179), (4, 60), (5, 3)],
  Y := -935116, P := 45760, Q := 0 }

def cases_254_12_d180 : List LP := [case_254_12_d180_0, case_254_12_d180_1, case_254_12_d180_2]

theorem cell_254_12_d180 : cellOK 254 12 180 cases_254_12_d180 = true := by
  decide +kernel

theorem noCode_254_12_d180 : ∀ h, 12 - 254 / 2 ≤ h → h ≤ 12 → ∀ A, ¬ DelsarteH 254 12 180 h A :=
  cellOK_semantic 254 12 180 cases_254_12_d180 cell_254_12_d180

/-! Cell [254,13]_4: live d_UB = 179, certified d_UB <= 178 (N1 unconditional). -/
def case_254_13_d179_0 : LP := {
  n := 254, M := 67108864, xs := fullXs 254 179,
  slo := 29360127, shi := 41943039,
  js := [(1, 191283), (2, 16148), (3, 1663), (4, 78), (5, 5)],
  Y := -649918, P := 0, Q := 0 }

def case_254_13_d179_1 : LP := {
  n := 254, M := 67108864, xs := evenXs 254 179,
  slo := 67108863, shi := 67108863,
  js := [(1, 870905), (2, 81556), (3, 6621), (4, 342), (5, 15)],
  Y := -4723926, P := 0, Q := 0 }

def case_254_13_d179_2 : LP := {
  n := 254, M := 67108864, xs := fullXs 254 179,
  slo := 16777215, shi := 16777215,
  js := [(1, 191283), (2, 16148), (3, 1663), (4, 78), (5, 5)],
  Y := -649918, P := 0, Q := 0 }

def cases_254_13_d179 : List LP := [case_254_13_d179_0, case_254_13_d179_1, case_254_13_d179_2]

theorem cell_254_13_d179 : cellOK 254 13 179 cases_254_13_d179 = true := by
  decide +kernel

theorem noCode_254_13_d179 : ∀ h, 13 - 254 / 2 ≤ h → h ≤ 13 → ∀ A, ¬ DelsarteH 254 13 179 h A :=
  cellOK_semantic 254 13 179 cases_254_13_d179 cell_254_13_d179

/-! Cell [254,14]_4: live d_UB = 178, certified d_UB <= 177 (N1 unconditional). -/
def case_254_14_d178_0 : LP := {
  n := 254, M := 268435456, xs := fullXs 254 178,
  slo := 117440511, shi := 167772159,
  js := [(1, 4476779), (2, 400049), (3, 44129), (4, 2459), (5, 161), (6, 3)],
  Y := -11649329, P := 0, Q := 0 }

def case_254_14_d178_1 : LP := {
  n := 254, M := 268435456, xs := evenXs 254 178,
  slo := 268435455, shi := 268435455,
  js := [(1, 22373191), (2, 2013733), (3, 225325), (4, 12367), (5, 805), (6, 15)],
  Y := -59383549, P := 0, Q := 0 }

def case_254_14_d178_2 : LP := {
  n := 254, M := 268435456, xs := fullXs 254 178,
  slo := 67108863, shi := 67108863,
  js := [(1, 14965085877), (2, 1305907239), (3, 143154891), (4, 8055993), (5, 538199), (6, 10077)],
  Y := -44262997443, P := 6091333248, Q := 0 }

def cases_254_14_d178 : List LP := [case_254_14_d178_0, case_254_14_d178_1, case_254_14_d178_2]

theorem cell_254_14_d178 : cellOK 254 14 178 cases_254_14_d178 = true := by
  decide +kernel

theorem noCode_254_14_d178 : ∀ h, 14 - 254 / 2 ≤ h → h ≤ 14 → ∀ A, ¬ DelsarteH 254 14 178 h A :=
  cellOK_semantic 254 14 178 cases_254_14_d178 cell_254_14_d178

/-! Cell [254,15]_4: live d_UB = 176, certified d_UB <= 175 (N1 unconditional). -/
def case_254_15_d176_0 : LP := {
  n := 254, M := 1073741824, xs := fullXs 254 176,
  slo := 469762047, shi := 671088639,
  js := [(1, 743474292), (2, 88376352), (3, 9203582), (4, 780272), (5, 55460), (6, 2880), (7, 105)],
  Y := -3806298672, P := 0, Q := 0 }

def case_254_15_d176_1 : LP := {
  n := 254, M := 1073741824, xs := evenXs 254 176,
  slo := 1073741823, shi := 1073741823,
  js := [(1, 159110864), (2, 18530956), (3, 1916538), (4, 163108), (5, 11576), (6, 612), (7, 21)],
  Y := -790073196, P := 0, Q := 0 }

def case_254_15_d176_2 : LP := {
  n := 254, M := 1073741824, xs := fullXs 254 176,
  slo := 268435455, shi := 268435455,
  js := [(1, 3171192807552), (2, 377078894052), (3, 39608615902), (4, 3349147052), (5, 234264600), (6, 12156140), (7, 426895)],
  Y := -16195555643652, P := 981332352000, Q := 0 }

def cases_254_15_d176 : List LP := [case_254_15_d176_0, case_254_15_d176_1, case_254_15_d176_2]

theorem cell_254_15_d176 : cellOK 254 15 176 cases_254_15_d176 = true := by
  decide +kernel

theorem noCode_254_15_d176 : ∀ h, 15 - 254 / 2 ≤ h → h ≤ 15 → ∀ A, ¬ DelsarteH 254 15 176 h A :=
  cellOK_semantic 254 15 176 cases_254_15_d176 cell_254_15_d176

/-! Cell [254,16]_4: live d_UB = 175, certified d_UB <= 174 (N1 unconditional). -/
def case_254_16_d175_0 : LP := {
  n := 254, M := 4294967296, xs := fullXs 254 175,
  slo := 1879048191, shi := 2684354559,
  js := [(1, 399802008), (2, 47419604), (3, 5570202), (4, 470076), (5, 39280), (6, 1980), (7, 105)],
  Y := -1692884916, P := 0, Q := 0 }

def case_254_16_d175_1 : LP := {
  n := 254, M := 4294967296, xs := evenXs 254 175,
  slo := 4294967295, shi := 4294967295,
  js := [(1, 159110864), (2, 18530956), (3, 1916538), (4, 163108), (5, 11576), (6, 612), (7, 21)],
  Y := -790073196, P := 0, Q := 0 }

def case_254_16_d175_2 : LP := {
  n := 254, M := 4294967296, xs := fullXs 254 175,
  slo := 1073741823, shi := 1073741823,
  js := [(1, 399802008), (2, 47419604), (3, 5570202), (4, 470076), (5, 39280), (6, 1980), (7, 105)],
  Y := -1692884916, P := 0, Q := 0 }

def cases_254_16_d175 : List LP := [case_254_16_d175_0, case_254_16_d175_1, case_254_16_d175_2]

theorem cell_254_16_d175 : cellOK 254 16 175 cases_254_16_d175 = true := by
  decide +kernel

theorem noCode_254_16_d175 : ∀ h, 16 - 254 / 2 ≤ h → h ≤ 16 → ∀ A, ¬ DelsarteH 254 16 175 h A :=
  cellOK_semantic 254 16 175 cases_254_16_d175 cell_254_16_d175

/-! Cell [254,17]_4: live d_UB = 174, certified d_UB <= 173 (N1 unconditional). -/
def case_254_17_d174_0 : LP := {
  n := 254, M := 17179869184, xs := fullXs 254 174,
  slo := 7516192767, shi := 10737418239,
  js := [(1, 263746060), (2, 29545448), (3, 4101318), (4, 332936), (5, 32620), (6, 1560), (7, 105)],
  Y := -501844728, P := 0, Q := 0 }

def case_254_17_d174_1 : LP := {
  n := 254, M := 17179869184, xs := evenXs 254 174,
  slo := 17179869183, shi := 17179869183,
  js := [(1, 87180488), (2, 9303228), (3, 1279550), (4, 104564), (5, 10320), (6, 500), (7, 35)],
  Y := -191248220, P := 0, Q := 0 }

def case_254_17_d174_2 : LP := {
  n := 254, M := 17179869184, xs := fullXs 254 174,
  slo := 4294967295, shi := 4294967295,
  js := [(1, 263746060), (2, 29545448), (3, 4101318), (4, 332936), (5, 32620), (6, 1560), (7, 105)],
  Y := -501844728, P := 0, Q := 0 }

def cases_254_17_d174 : List LP := [case_254_17_d174_0, case_254_17_d174_1, case_254_17_d174_2]

theorem cell_254_17_d174 : cellOK 254 17 174 cases_254_17_d174 = true := by
  decide +kernel

theorem noCode_254_17_d174 : ∀ h, 17 - 254 / 2 ≤ h → h ≤ 17 → ∀ A, ¬ DelsarteH 254 17 174 h A :=
  cellOK_semantic 254 17 174 cases_254_17_d174 cell_254_17_d174

/-! Cell [254,18]_4: live d_UB = 173, certified d_UB <= 172 (N1 unconditional). -/
def case_254_18_d173_0 : LP := {
  n := 254, M := 68719476736, xs := fullXs 254 173,
  slo := 30064771071, shi := 42949672959,
  js := [(1, 7436356688), (2, 860040248), (3, 127774534), (4, 11269066), (5, 1154440), (6, 68400), (7, 4515), (8, 105)],
  Y := -7559632709, P := 0, Q := 0 }

def case_254_18_d173_1 : LP := {
  n := 254, M := 68719476736, xs := evenXs 254 173,
  slo := 68719476735, shi := 68719476735,
  js := [(1, 87180488), (2, 9303228), (3, 1279550), (4, 104564), (5, 10320), (6, 500), (7, 35)],
  Y := -191248220, P := 0, Q := 0 }

def case_254_18_d173_2 : LP := {
  n := 254, M := 68719476736, xs := fullXs 254 173,
  slo := 17179869183, shi := 17179869183,
  js := [(1, 501963346561221664), (2, 54867262696587232), (3, 8276831687570618), (4, 720151099805318), (5, 75199042221320), (6, 4421308339320), (7, 301811527605), (8, 7126451115)],
  Y := -599145152012943127, P := 183367641804931584, Q := 0 }

def cases_254_18_d173 : List LP := [case_254_18_d173_0, case_254_18_d173_1, case_254_18_d173_2]

theorem cell_254_18_d173 : cellOK 254 18 173 cases_254_18_d173 = true := by
  decide +kernel

theorem noCode_254_18_d173 : ∀ h, 18 - 254 / 2 ≤ h → h ≤ 18 → ∀ A, ¬ DelsarteH 254 18 173 h A :=
  cellOK_semantic 254 18 173 cases_254_18_d173 cell_254_18_d173

/-! Cell [254,19]_4: live d_UB = 172, certified d_UB <= 171 (N1 unconditional). -/
def case_254_19_d172_0 : LP := {
  n := 254, M := 274877906944, xs := fullXs 254 172,
  slo := 120259084287, shi := 171798691839,
  js := [(1, 167751476319), (2, 25101749624), (3, 3259057254), (4, 361551084), (5, 35097350), (6, 2877240), (7, 193935), (8, 9730), (9, 315)],
  Y := -690333063714, P := 0, Q := 0 }

def case_254_19_d172_1 : LP := {
  n := 254, M := 274877906944, xs := evenXs 254 172,
  slo := 274877906943, shi := 274877906943,
  js := [(1, 24846597593), (2, 3519362744), (3, 459068930), (4, 50451956), (5, 4942970), (6, 408920), (7, 27725), (8, 1430), (9, 45)],
  Y := -107334144422, P := 0, Q := 0 }

def case_254_19_d172_2 : LP := {
  n := 254, M := 274877906944, xs := fullXs 254 172,
  slo := 68719476735, shi := 68719476735,
  js := [(1, 167751476319), (2, 25101749624), (3, 3259057254), (4, 361551084), (5, 35097350), (6, 2877240), (7, 193935), (8, 9730), (9, 315)],
  Y := -690333063714, P := 0, Q := 0 }

def cases_254_19_d172 : List LP := [case_254_19_d172_0, case_254_19_d172_1, case_254_19_d172_2]

theorem cell_254_19_d172 : cellOK 254 19 172 cases_254_19_d172 = true := by
  decide +kernel

theorem noCode_254_19_d172 : ∀ h, 19 - 254 / 2 ≤ h → h ≤ 19 → ∀ A, ¬ DelsarteH 254 19 172 h A :=
  cellOK_semantic 254 19 172 cases_254_19_d172 cell_254_19_d172

/-! Cell [254,20]_4: live d_UB = 171, certified d_UB <= 169 (N1 unconditional). -/
def case_254_20_d171_0 : LP := {
  n := 254, M := 1099511627776, xs := fullXs 254 171,
  slo := 481036337151, shi := 687194767359,
  js := [(1, 9827994489), (2, 1405374168), (3, 197808642), (4, 22015020), (5, 2412570), (6, 202200), (7, 16685), (8, 850), (9, 45)],
  Y := -38333886354, P := 0, Q := 0 }

def case_254_20_d171_1 : LP := {
  n := 254, M := 1099511627776, xs := evenXs 254 171,
  slo := 1099511627775, shi := 1099511627775,
  js := [(1, 24846597593), (2, 3519362744), (3, 459068930), (4, 50451956), (5, 4942970), (6, 408920), (7, 27725), (8, 1430), (9, 45)],
  Y := -107334144422, P := 0, Q := 0 }

def case_254_20_d171_2 : LP := {
  n := 254, M := 1099511627776, xs := fullXs 254 171,
  slo := 274877906943, shi := 274877906943,
  js := [(1, 9827994489), (2, 1405374168), (3, 197808642), (4, 22015020), (5, 2412570), (6, 202200), (7, 16685), (8, 850), (9, 45)],
  Y := -38333886354, P := 0, Q := 0 }

def cases_254_20_d171 : List LP := [case_254_20_d171_0, case_254_20_d171_1, case_254_20_d171_2]

theorem cell_254_20_d171 : cellOK 254 20 171 cases_254_20_d171 = true := by
  decide +kernel

theorem noCode_254_20_d171 : ∀ h, 20 - 254 / 2 ≤ h → h ≤ 20 → ∀ A, ¬ DelsarteH 254 20 171 h A :=
  cellOK_semantic 254 20 171 cases_254_20_d171 cell_254_20_d171

def case_254_20_d170_0 : LP := {
  n := 254, M := 1099511627776, xs := fullXs 254 170,
  slo := 481036337151, shi := 687194767359,
  js := [(1, 5996838441), (2, 808593960), (3, 132990522), (4, 14267700), (5, 1778250), (6, 144040), (7, 13825), (8, 670), (9, 45)],
  Y := -10515376542, P := 0, Q := 0 }

def case_254_20_d170_1 : LP := {
  n := 254, M := 1099511627776, xs := evenXs 254 170,
  slo := 1099511627775, shi := 1099511627775,
  js := [(1, 42283169775), (2, 5756433480), (3, 964878846), (4, 102859100), (5, 12922390), (6, 1031400), (7, 99155), (8, 4690), (9, 315)],
  Y := -90119822562, P := 0, Q := 0 }

def case_254_20_d170_2 : LP := {
  n := 254, M := 1099511627776, xs := fullXs 254 170,
  slo := 274877906943, shi := 274877906943,
  js := [(1, 1987709427), (2, 263218392), (3, 43144530), (4, 4616416), (5, 578350), (6, 46760), (7, 4525), (8, 220), (9, 15)],
  Y := -3878517060, P := 726156288, Q := 0 }

def cases_254_20_d170 : List LP := [case_254_20_d170_0, case_254_20_d170_1, case_254_20_d170_2]

theorem cell_254_20_d170 : cellOK 254 20 170 cases_254_20_d170 = true := by
  decide +kernel

theorem noCode_254_20_d170 : ∀ h, 20 - 254 / 2 ≤ h → h ≤ 20 → ∀ A, ¬ DelsarteH 254 20 170 h A :=
  cellOK_semantic 254 20 170 cases_254_20_d170 cell_254_20_d170

/-! Cell [255,7]_4: live d_UB = 188, certified d_UB <= 187 (N1 unconditional). -/
def case_255_7_d188_0 : LP := {
  n := 255, M := 16384, xs := fullXs 255 188,
  slo := 7167, shi := 10239,
  js := [(1, 2457), (2, 115), (3, 3)],
  Y := -26865, P := 10336, Q := 0 }

def case_255_7_d188_1 : LP := {
  n := 255, M := 16384, xs := evenXs 255 188,
  slo := 16383, shi := 16383,
  js := [(1, 2033), (2, 103), (3, 3)],
  Y := -18309, P := 0, Q := 0 }

def case_255_7_d188_2 : LP := {
  n := 255, M := 16384, xs := fullXs 255 188,
  slo := 4095, shi := 4095,
  js := [(1, 2905), (2, 131), (3, 3)],
  Y := -28449, P := 12768, Q := 0 }

def cases_255_7_d188 : List LP := [case_255_7_d188_0, case_255_7_d188_1, case_255_7_d188_2]

theorem cell_255_7_d188 : cellOK 255 7 188 cases_255_7_d188 = true := by
  decide +kernel

theorem noCode_255_7_d188 : ∀ h, 7 - 255 / 2 ≤ h → h ≤ 7 → ∀ A, ¬ DelsarteH 255 7 188 h A :=
  cellOK_semantic 255 7 188 cases_255_7_d188 cell_255_7_d188

/-! Cell [255,8]_4: live d_UB = 186, certified d_UB <= 185 (N1 unconditional). -/
def case_255_8_d186_0 : LP := {
  n := 255, M := 65536, xs := fullXs 255 186,
  slo := 28671, shi := 40959,
  js := [(1, 1105), (2, 59), (3, 3)],
  Y := -6705, P := 0, Q := 0 }

def case_255_8_d186_1 : LP := {
  n := 255, M := 65536, xs := evenXs 255 186,
  slo := 65535, shi := 65535,
  js := [(1, 379), (2, 21), (3, 1)],
  Y := -2255, P := 0, Q := 0 }

def case_255_8_d186_2 : LP := {
  n := 255, M := 65536, xs := fullXs 255 186,
  slo := 16383, shi := 16383,
  js := [(1, 1209), (2, 59), (3, 3)],
  Y := -10761, P := 6240, Q := 0 }

def cases_255_8_d186 : List LP := [case_255_8_d186_0, case_255_8_d186_1, case_255_8_d186_2]

theorem cell_255_8_d186 : cellOK 255 8 186 cases_255_8_d186 = true := by
  decide +kernel

theorem noCode_255_8_d186 : ∀ h, 8 - 255 / 2 ≤ h → h ≤ 8 → ∀ A, ¬ DelsarteH 255 8 186 h A :=
  cellOK_semantic 255 8 186 cases_255_8_d186 cell_255_8_d186

/-! Cell [255,9]_4: live d_UB = 185, certified d_UB <= 184 (N1 unconditional). -/
def case_255_9_d185_0 : LP := {
  n := 255, M := 262144, xs := fullXs 255 185,
  slo := 114687, shi := 163839,
  js := [(1, 291), (2, 13), (3, 1)],
  Y := -975, P := 0, Q := 0 }

def case_255_9_d185_1 : LP := {
  n := 255, M := 262144, xs := evenXs 255 185,
  slo := 262143, shi := 262143,
  js := [(1, 379), (2, 21), (3, 1)],
  Y := -2255, P := 0, Q := 0 }

def case_255_9_d185_2 : LP := {
  n := 255, M := 262144, xs := fullXs 255 185,
  slo := 65535, shi := 65535,
  js := [(1, 291), (2, 13), (3, 1)],
  Y := -975, P := 0, Q := 0 }

def cases_255_9_d185 : List LP := [case_255_9_d185_0, case_255_9_d185_1, case_255_9_d185_2]

theorem cell_255_9_d185 : cellOK 255 9 185 cases_255_9_d185 = true := by
  decide +kernel

theorem noCode_255_9_d185 : ∀ h, 9 - 255 / 2 ≤ h → h ≤ 9 → ∀ A, ¬ DelsarteH 255 9 185 h A :=
  cellOK_semantic 255 9 185 cases_255_9_d185 cell_255_9_d185

/-! Cell [255,10]_4: live d_UB = 184, certified d_UB <= 183 (N1 unconditional). -/
def case_255_10_d184_0 : LP := {
  n := 255, M := 1048576, xs := fullXs 255 184,
  slo := 458751, shi := 655359,
  js := [(1, 17824), (2, 898), (3, 72), (4, 1)],
  Y := -43605, P := 0, Q := 0 }

def case_255_10_d184_1 : LP := {
  n := 255, M := 1048576, xs := evenXs 255 184,
  slo := 1048575, shi := 1048575,
  js := [(1, 17322), (2, 804), (3, 70), (4, 1)],
  Y := -44427, P := 0, Q := 0 }

def case_255_10_d184_2 : LP := {
  n := 255, M := 1048576, xs := fullXs 255 184,
  slo := 262143, shi := 262143,
  js := [(1, 5987594), (2, 327368), (3, 24182), (4, 331)],
  Y := -16972205, P := 2805920, Q := 0 }

def cases_255_10_d184 : List LP := [case_255_10_d184_0, case_255_10_d184_1, case_255_10_d184_2]

theorem cell_255_10_d184 : cellOK 255 10 184 cases_255_10_d184 = true := by
  decide +kernel

theorem noCode_255_10_d184 : ∀ h, 10 - 255 / 2 ≤ h → h ≤ 10 → ∀ A, ¬ DelsarteH 255 10 184 h A :=
  cellOK_semantic 255 10 184 cases_255_10_d184 cell_255_10_d184

/-! Cell [255,11]_4: live d_UB = 183, certified d_UB <= 181 (N1 unconditional). -/
def case_255_11_d183_0 : LP := {
  n := 255, M := 4194304, xs := fullXs 255 183,
  slo := 1835007, shi := 2621439,
  js := [(1, 1568361), (2, 114766), (3, 7842), (4, 303), (5, 5)],
  Y := -7823475, P := 0, Q := 0 }

def case_255_11_d183_1 : LP := {
  n := 255, M := 4194304, xs := evenXs 255 183,
  slo := 4194303, shi := 4194303,
  js := [(1, 17322), (2, 804), (3, 70), (4, 1)],
  Y := -44427, P := 0, Q := 0 }

def case_255_11_d183_2 : LP := {
  n := 255, M := 4194304, xs := fullXs 255 183,
  slo := 1048575, shi := 1048575,
  js := [(1, 1568361), (2, 114766), (3, 7842), (4, 303), (5, 5)],
  Y := -7823475, P := 0, Q := 0 }

def cases_255_11_d183 : List LP := [case_255_11_d183_0, case_255_11_d183_1, case_255_11_d183_2]

theorem cell_255_11_d183 : cellOK 255 11 183 cases_255_11_d183 = true := by
  decide +kernel

theorem noCode_255_11_d183 : ∀ h, 11 - 255 / 2 ≤ h → h ≤ 11 → ∀ A, ¬ DelsarteH 255 11 183 h A :=
  cellOK_semantic 255 11 183 cases_255_11_d183 cell_255_11_d183

def case_255_11_d182_0 : LP := {
  n := 255, M := 4194304, xs := fullXs 255 182,
  slo := 1835007, shi := 2621439,
  js := [(1, 601585), (2, 52846), (3, 3674), (4, 179), (5, 5)],
  Y := -3564175, P := 0, Q := 0 }

def case_255_11_d182_1 : LP := {
  n := 255, M := 4194304, xs := evenXs 255 182,
  slo := 4194303, shi := 4194303,
  js := [(1, 564341), (2, 48858), (3, 3430), (4, 171), (5, 5)],
  Y := -3612955, P := 0, Q := 0 }

def case_255_11_d182_2 : LP := {
  n := 255, M := 4194304, xs := fullXs 255 182,
  slo := 1048575, shi := 1048575,
  js := [(1, 774197), (2, 63282), (3, 4134), (4, 191), (5, 5)],
  Y := -6080175, P := 7479680, Q := 0 }

def cases_255_11_d182 : List LP := [case_255_11_d182_0, case_255_11_d182_1, case_255_11_d182_2]

theorem cell_255_11_d182 : cellOK 255 11 182 cases_255_11_d182 = true := by
  decide +kernel

theorem noCode_255_11_d182 : ∀ h, 11 - 255 / 2 ≤ h → h ≤ 11 → ∀ A, ¬ DelsarteH 255 11 182 h A :=
  cellOK_semantic 255 11 182 cases_255_11_d182 cell_255_11_d182

/-! Cell [255,12]_4: live d_UB = 181, certified d_UB <= 179 (N1 unconditional). -/
def case_255_12_d181_0 : LP := {
  n := 255, M := 16777216, xs := fullXs 255 181,
  slo := 7340031, shi := 10485759,
  js := [(1, 320385), (2, 28998), (3, 2282), (4, 119), (5, 5)],
  Y := -1853139, P := 0, Q := 0 }

def case_255_12_d181_1 : LP := {
  n := 255, M := 16777216, xs := evenXs 255 181,
  slo := 16777215, shi := 16777215,
  js := [(1, 564341), (2, 48858), (3, 3430), (4, 171), (5, 5)],
  Y := -3612955, P := 0, Q := 0 }

def case_255_12_d181_2 : LP := {
  n := 255, M := 16777216, xs := fullXs 255 181,
  slo := 4194303, shi := 4194303,
  js := [(1, 320385), (2, 28998), (3, 2282), (4, 119), (5, 5)],
  Y := -1853139, P := 0, Q := 0 }

def cases_255_12_d181 : List LP := [case_255_12_d181_0, case_255_12_d181_1, case_255_12_d181_2]

theorem cell_255_12_d181 : cellOK 255 12 181 cases_255_12_d181 = true := by
  decide +kernel

theorem noCode_255_12_d181 : ∀ h, 12 - 255 / 2 ≤ h → h ≤ 12 → ∀ A, ¬ DelsarteH 255 12 181 h A :=
  cellOK_semantic 255 12 181 cases_255_12_d181 cell_255_12_d181

def case_255_12_d180_0 : LP := {
  n := 255, M := 16777216, xs := fullXs 255 180,
  slo := 7340031, shi := 10485759,
  js := [(1, 126571), (2, 10834), (3, 1026), (4, 51), (5, 3)],
  Y := -555403, P := 45760, Q := 0 }

def case_255_12_d180_1 : LP := {
  n := 255, M := 16777216, xs := evenXs 255 180,
  slo := 16777215, shi := 16777215,
  js := [(1, 677807), (2, 64366), (3, 5730), (4, 297), (5, 15)],
  Y := -2690505, P := 0, Q := 0 }

def case_255_12_d180_2 : LP := {
  n := 255, M := 16777216, xs := fullXs 255 180,
  slo := 4194303, shi := 4194303,
  js := [(1, 126571), (2, 10834), (3, 1026), (4, 51), (5, 3)],
  Y := -555403, P := 45760, Q := 0 }

def cases_255_12_d180 : List LP := [case_255_12_d180_0, case_255_12_d180_1, case_255_12_d180_2]

theorem cell_255_12_d180 : cellOK 255 12 180 cases_255_12_d180 = true := by
  decide +kernel

theorem noCode_255_12_d180 : ∀ h, 12 - 255 / 2 ≤ h → h ≤ 12 → ∀ A, ¬ DelsarteH 255 12 180 h A :=
  cellOK_semantic 255 12 180 cases_255_12_d180 cell_255_12_d180

/-! Cell [255,13]_4: live d_UB = 180, certified d_UB <= 178 (N1 unconditional). -/
def case_255_13_d180_0 : LP := {
  n := 255, M := 67108864, xs := fullXs 255 180,
  slo := 29360127, shi := 41943039,
  js := [(1, 652227), (2, 58634), (3, 5406), (4, 273), (5, 15)],
  Y := -2614005, P := 0, Q := 0 }

def case_255_13_d180_1 : LP := {
  n := 255, M := 67108864, xs := evenXs 255 180,
  slo := 67108863, shi := 67108863,
  js := [(1, 677807), (2, 64366), (3, 5730), (4, 297), (5, 15)],
  Y := -2690505, P := 0, Q := 0 }

def case_255_13_d180_2 : LP := {
  n := 255, M := 67108864, xs := fullXs 255 180,
  slo := 16777215, shi := 16777215,
  js := [(1, 652227), (2, 58634), (3, 5406), (4, 273), (5, 15)],
  Y := -2614005, P := 0, Q := 0 }

def cases_255_13_d180 : List LP := [case_255_13_d180_0, case_255_13_d180_1, case_255_13_d180_2]

theorem cell_255_13_d180 : cellOK 255 13 180 cases_255_13_d180 = true := by
  decide +kernel

theorem noCode_255_13_d180 : ∀ h, 13 - 255 / 2 ≤ h → h ≤ 13 → ∀ A, ¬ DelsarteH 255 13 180 h A :=
  cellOK_semantic 255 13 180 cases_255_13_d180 cell_255_13_d180

def case_255_13_d179_0 : LP := {
  n := 255, M := 67108864, xs := fullXs 255 179,
  slo := 29360127, shi := 41943039,
  js := [(1, 467127), (2, 33898), (3, 4266), (4, 183), (5, 15)],
  Y := -721455, P := 0, Q := 210496 }

def case_255_13_d179_1 : LP := {
  n := 255, M := 67108864, xs := evenXs 255 179,
  slo := 67108863, shi := 67108863,
  js := [(1, 677807), (2, 64366), (3, 5730), (4, 297), (5, 15)],
  Y := -2690505, P := 0, Q := 0 }

def case_255_13_d179_2 : LP := {
  n := 255, M := 67108864, xs := fullXs 255 179,
  slo := 16777215, shi := 16777215,
  js := [(1, 467127), (2, 33898), (3, 4266), (4, 183), (5, 15)],
  Y := -721455, P := 0, Q := 210496 }

def cases_255_13_d179 : List LP := [case_255_13_d179_0, case_255_13_d179_1, case_255_13_d179_2]

theorem cell_255_13_d179 : cellOK 255 13 179 cases_255_13_d179 = true := by
  decide +kernel

theorem noCode_255_13_d179 : ∀ h, 13 - 255 / 2 ≤ h → h ≤ 13 → ∀ A, ¬ DelsarteH 255 13 179 h A :=
  cellOK_semantic 255 13 179 cases_255_13_d179 cell_255_13_d179

/-! Cell [255,14]_4: live d_UB = 179, certified d_UB <= 178 (N1 unconditional). -/
def case_255_14_d179_0 : LP := {
  n := 255, M := 268435456, xs := fullXs 255 179,
  slo := 117440511, shi := 167772159,
  js := [(1, 156105), (2, 11726), (3, 1474), (4, 63), (5, 5)],
  Y := -181603, P := 0, Q := 0 }

def case_255_14_d179_1 : LP := {
  n := 255, M := 268435456, xs := evenXs 255 179,
  slo := 268435455, shi := 268435455,
  js := [(1, 677807), (2, 64366), (3, 5730), (4, 297), (5, 15)],
  Y := -2690505, P := 0, Q := 0 }

def case_255_14_d179_2 : LP := {
  n := 255, M := 268435456, xs := fullXs 255 179,
  slo := 67108863, shi := 67108863,
  js := [(1, 156105), (2, 11726), (3, 1474), (4, 63), (5, 5)],
  Y := -181603, P := 0, Q := 0 }

def cases_255_14_d179 : List LP := [case_255_14_d179_0, case_255_14_d179_1, case_255_14_d179_2]

theorem cell_255_14_d179 : cellOK 255 14 179 cases_255_14_d179 = true := by
  decide +kernel

theorem noCode_255_14_d179 : ∀ h, 14 - 255 / 2 ≤ h → h ≤ 14 → ∀ A, ¬ DelsarteH 255 14 179 h A :=
  cellOK_semantic 255 14 179 cases_255_14_d179 cell_255_14_d179

/-! Cell [255,15]_4: live d_UB = 177, certified d_UB <= 176 (N1 unconditional). -/
def case_255_15_d177_0 : LP := {
  n := 255, M := 1073741824, xs := fullXs 255 177,
  slo := 469762047, shi := 671088639,
  js := [(1, 194692483), (2, 22875959), (3, 2321535), (4, 193313), (5, 13225), (6, 669), (7, 21)],
  Y := -965345355, P := 0, Q := 0 }

def case_255_15_d177_1 : LP := {
  n := 255, M := 1073741824, xs := evenXs 255 177,
  slo := 1073741823, shi := 1073741823,
  js := [(1, 1319069093), (2, 136134305), (3, 14509193), (4, 991271), (5, 62575), (6, 2315), (7, 35)],
  Y := -4710355565, P := 0, Q := 0 }

def case_255_15_d177_2 : LP := {
  n := 255, M := 1073741824, xs := fullXs 255 177,
  slo := 268435455, shi := 268435455,
  js := [(1, 16439670275907), (2, 1895920674471), (3, 192954217455), (4, 16113202817), (5, 1114012425), (6, 57410061), (7, 1860229)],
  Y := -86266510422795, P := 4009443609600, Q := 0 }

def cases_255_15_d177 : List LP := [case_255_15_d177_0, case_255_15_d177_1, case_255_15_d177_2]

theorem cell_255_15_d177 : cellOK 255 15 177 cases_255_15_d177 = true := by
  decide +kernel

theorem noCode_255_15_d177 : ∀ h, 15 - 255 / 2 ≤ h → h ≤ 15 → ∀ A, ¬ DelsarteH 255 15 177 h A :=
  cellOK_semantic 255 15 177 cases_255_15_d177 cell_255_15_d177

/-! Cell [255,16]_4: live d_UB = 176, certified d_UB <= 175 (N1 unconditional). -/
def case_255_16_d176_0 : LP := {
  n := 255, M := 4294967296, xs := fullXs 255 176,
  slo := 1879048191, shi := 2684354559,
  js := [(1, 33025545), (2, 4040673), (3, 447237), (4, 38431), (5, 2987), (6, 155), (7, 7)],
  Y := -146707365, P := 0, Q := 0 }

def case_255_16_d176_1 : LP := {
  n := 255, M := 4294967296, xs := evenXs 255 176,
  slo := 4294967295, shi := 4294967295,
  js := [(1, 484278927), (2, 58294731), (3, 6412059), (4, 549325), (5, 43565), (6, 2265), (7, 105)],
  Y := -2259877455, P := 0, Q := 0 }

def case_255_16_d176_2 : LP := {
  n := 255, M := 4294967296, xs := fullXs 255 176,
  slo := 1073741823, shi := 1073741823,
  js := [(1, 4333346955), (2, 529857393), (3, 59014935), (4, 5066983), (5, 392705), (6, 20315), (7, 925)],
  Y := -20026020621, P := 916920576, Q := 0 }

def cases_255_16_d176 : List LP := [case_255_16_d176_0, case_255_16_d176_1, case_255_16_d176_2]

theorem cell_255_16_d176 : cellOK 255 16 176 cases_255_16_d176 = true := by
  decide +kernel

theorem noCode_255_16_d176 : ∀ h, 16 - 255 / 2 ≤ h → h ≤ 16 → ∀ A, ¬ DelsarteH 255 16 176 h A :=
  cellOK_semantic 255 16 176 cases_255_16_d176 cell_255_16_d176

/-! Cell [255,17]_4: live d_UB = 175, certified d_UB <= 174 (N1 unconditional). -/
def case_255_17_d175_0 : LP := {
  n := 255, M := 17179869184, xs := fullXs 255 175,
  slo := 7516192767, shi := 10737418239,
  js := [(1, 297760047), (2, 34013987), (3, 4468539), (4, 367221), (5, 34285), (6, 1665), (7, 105)],
  Y := -799604775, P := 0, Q := 0 }

def case_255_17_d175_1 : LP := {
  n := 255, M := 17179869184, xs := evenXs 255 175,
  slo := 17179869183, shi := 17179869183,
  js := [(1, 484278927), (2, 58294731), (3, 6412059), (4, 549325), (5, 43565), (6, 2265), (7, 105)],
  Y := -2259877455, P := 0, Q := 0 }

def case_255_17_d175_2 : LP := {
  n := 255, M := 17179869184, xs := fullXs 255 175,
  slo := 4294967295, shi := 4294967295,
  js := [(1, 297760047), (2, 34013987), (3, 4468539), (4, 367221), (5, 34285), (6, 1665), (7, 105)],
  Y := -799604775, P := 0, Q := 0 }

def cases_255_17_d175 : List LP := [case_255_17_d175_0, case_255_17_d175_1, case_255_17_d175_2]

theorem cell_255_17_d175 : cellOK 255 17 175 cases_255_17_d175 = true := by
  decide +kernel

theorem noCode_255_17_d175 : ∀ h, 17 - 255 / 2 ≤ h → h ≤ 17 → ∀ A, ¬ DelsarteH 255 17 175 h A :=
  cellOK_semantic 255 17 175 cases_255_17_d175 cell_255_17_d175

/-! Cell [255,18]_4: live d_UB = 174, certified d_UB <= 173 (N1 unconditional). -/
def case_255_18_d174_0 : LP := {
  n := 255, M := 68719476736, xs := fullXs 255 174,
  slo := 30064771071, shi := 42949672959,
  js := [(1, 8436667996), (2, 1000311308), (3, 140271060), (4, 12496526), (5, 1227460), (6, 73020), (7, 4620), (8, 105)],
  Y := -15996300705, P := 0, Q := 0 }

def case_255_18_d174_1 : LP := {
  n := 255, M := 68719476736, xs := evenXs 255 174,
  slo := 68719476735, shi := 68719476735,
  js := [(1, 2757534791), (2, 312930203), (3, 43270499), (4, 3881891), (5, 383285), (6, 23105), (7, 1505), (8, 35)],
  Y := -6103468094, P := 0, Q := 0 }

def case_255_18_d174_2 : LP := {
  n := 255, M := 68719476736, xs := fullXs 255 174,
  slo := 17179869183, shi := 17179869183,
  js := [(1, 8436667996), (2, 1000311308), (3, 140271060), (4, 12496526), (5, 1227460), (6, 73020), (7, 4620), (8, 105)],
  Y := -15996300705, P := 0, Q := 0 }

def cases_255_18_d174 : List LP := [case_255_18_d174_0, case_255_18_d174_1, case_255_18_d174_2]

theorem cell_255_18_d174 : cellOK 255 18 174 cases_255_18_d174 = true := by
  decide +kernel

theorem noCode_255_18_d174 : ∀ h, 18 - 255 / 2 ≤ h → h ≤ 18 → ∀ A, ¬ DelsarteH 255 18 174 h A :=
  cellOK_semantic 255 18 174 cases_255_18_d174 cell_255_18_d174

/-! Cell [255,19]_4: live d_UB = 173, certified d_UB <= 171 (N1 unconditional). -/
def case_255_19_d173_0 : LP := {
  n := 255, M := 274877906944, xs := fullXs 255 173,
  slo := 120259084287, shi := 171798691839,
  js := [(1, 78667182817), (2, 11312610924), (3, 1464670276), (4, 157985298), (5, 15109790), (6, 1205340), (7, 78260), (8, 3815), (9, 105)],
  Y := -314573698655, P := 0, Q := 0 }

def case_255_19_d173_1 : LP := {
  n := 255, M := 274877906944, xs := evenXs 255 173,
  slo := 274877906943, shi := 274877906943,
  js := [(1, 2757534791), (2, 312930203), (3, 43270499), (4, 3881891), (5, 383285), (6, 23105), (7, 1505), (8, 35)],
  Y := -6103468094, P := 0, Q := 0 }

def case_255_19_d173_2 : LP := {
  n := 255, M := 274877906944, xs := fullXs 255 173,
  slo := 68719476735, shi := 68719476735,
  js := [(1, 9196893705559162738), (2, 1293535859448156298), (3, 167788674539983674), (4, 18066653970769464), (5, 1736619896012070), (6, 139267226859350), (7, 9124668685790), (8, 452252980025), (9, 12707004240)],
  Y := -38783164628127506575, P := 1522558916223561216, Q := 0 }

def cases_255_19_d173 : List LP := [case_255_19_d173_0, case_255_19_d173_1, case_255_19_d173_2]

theorem cell_255_19_d173 : cellOK 255 19 173 cases_255_19_d173 = true := by
  decide +kernel

theorem noCode_255_19_d173 : ∀ h, 19 - 255 / 2 ≤ h → h ≤ 19 → ∀ A, ¬ DelsarteH 255 19 173 h A :=
  cellOK_semantic 255 19 173 cases_255_19_d173 cell_255_19_d173

def case_255_19_d172_0 : LP := {
  n := 255, M := 274877906944, xs := fullXs 255 172,
  slo := 120259084287, shi := 171798691839,
  js := [(1, 1870905871168), (2, 276875327434), (3, 37126335730), (4, 4191193528), (5, 435586090), (6, 36948310), (7, 2816630), (8, 146825), (9, 6510)],
  Y := -7747815848575, P := 0, Q := 390476579328 }

def case_255_19_d172_1 : LP := {
  n := 255, M := 274877906944, xs := evenXs 255 172,
  slo := 274877906943, shi := 274877906943,
  js := [(1, 13557727433), (2, 2030097584), (3, 272217368), (4, 30928142), (5, 3187010), (6, 270440), (7, 20240), (8, 1055), (9, 45)],
  Y := -56896495067, P := 0, Q := 0 }

def case_255_19_d172_2 : LP := {
  n := 255, M := 274877906944, xs := fullXs 255 172,
  slo := 68719476735, shi := 68719476735,
  js := [(1, 8394554807611), (2, 1192297382416), (3, 160731497080), (4, 18030092782), (5, 1900470790), (6, 161164840), (7, 12645920), (8, 662375), (9, 31815)],
  Y := -36513232021651, P := 1822224036864, Q := 0 }

def cases_255_19_d172 : List LP := [case_255_19_d172_0, case_255_19_d172_1, case_255_19_d172_2]

theorem cell_255_19_d172 : cellOK 255 19 172 cases_255_19_d172 = true := by
  decide +kernel

theorem noCode_255_19_d172 : ∀ h, 19 - 255 / 2 ≤ h → h ≤ 19 → ∀ A, ¬ DelsarteH 255 19 172 h A :=
  cellOK_semantic 255 19 172 cases_255_19_d172 cell_255_19_d172

/-! Cell [255,20]_4: live d_UB = 172, certified d_UB <= 170 (N1 unconditional). -/
def case_255_20_d172_0 : LP := {
  n := 255, M := 1099511627776, xs := fullXs 255 172,
  slo := 481036337151, shi := 687194767359,
  js := [(1, 28911843905), (2, 4194230012), (3, 563850980), (4, 63459194), (5, 6640190), (6, 563180), (7, 43540), (8, 2275), (9, 105)],
  Y := -119607454043, P := 0, Q := 0 }

def case_255_20_d172_1 : LP := {
  n := 255, M := 1099511627776, xs := evenXs 255 172,
  slo := 1099511627775, shi := 1099511627775,
  js := [(1, 13557727433), (2, 2030097584), (3, 272217368), (4, 30928142), (5, 3187010), (6, 270440), (7, 20240), (8, 1055), (9, 45)],
  Y := -56896495067, P := 0, Q := 0 }

def case_255_20_d172_2 : LP := {
  n := 255, M := 1099511627776, xs := fullXs 255 172,
  slo := 274877906943, shi := 274877906943,
  js := [(1, 28911843905), (2, 4194230012), (3, 563850980), (4, 63459194), (5, 6640190), (6, 563180), (7, 43540), (8, 2275), (9, 105)],
  Y := -119607454043, P := 0, Q := 0 }

def cases_255_20_d172 : List LP := [case_255_20_d172_0, case_255_20_d172_1, case_255_20_d172_2]

theorem cell_255_20_d172 : cellOK 255 20 172 cases_255_20_d172 = true := by
  decide +kernel

theorem noCode_255_20_d172 : ∀ h, 20 - 255 / 2 ≤ h → h ≤ 20 → ∀ A, ¬ DelsarteH 255 20 172 h A :=
  cellOK_semantic 255 20 172 cases_255_20_d172 cell_255_20_d172

def case_255_20_d171_0 : LP := {
  n := 255, M := 1099511627776, xs := fullXs 255 171,
  slo := 481036337151, shi := 687194767359,
  js := [(1, 6954627453), (2, 957789012), (3, 149195052), (4, 16204530), (5, 1936830), (6, 158580), (7, 14540), (8, 715), (9, 45)],
  Y := -17470003995, P := 0, Q := 0 }

def case_255_20_d171_1 : LP := {
  n := 255, M := 1099511627776, xs := evenXs 255 171,
  slo := 1099511627775, shi := 1099511627775,
  js := [(1, 13557727433), (2, 2030097584), (3, 272217368), (4, 30928142), (5, 3187010), (6, 270440), (7, 20240), (8, 1055), (9, 45)],
  Y := -56896495067, P := 0, Q := 0 }

def case_255_20_d171_2 : LP := {
  n := 255, M := 1099511627776, xs := fullXs 255 171,
  slo := 274877906943, shi := 274877906943,
  js := [(1, 289224197970), (2, 40304242422), (3, 6292099974), (4, 684300684), (5, 81527330), (6, 6679930), (7, 609090), (8, 29865), (9, 1860)],
  Y := -756843265083, P := 67895612928, Q := 0 }

def cases_255_20_d171 : List LP := [case_255_20_d171_0, case_255_20_d171_1, case_255_20_d171_2]

theorem cell_255_20_d171 : cellOK 255 20 171 cases_255_20_d171 = true := by
  decide +kernel

theorem noCode_255_20_d171 : ∀ h, 20 - 255 / 2 ≤ h → h ≤ 20 → ∀ A, ¬ DelsarteH 255 20 171 h A :=
  cellOK_semantic 255 20 171 cases_255_20_d171 cell_255_20_d171

/-! Cell [256,8]_4: live d_UB = 187, certified d_UB <= 185 (N1 unconditional). -/
def case_256_8_d187_0 : LP := {
  n := 256, M := 65536, xs := fullXs 256 187,
  slo := 28671, shi := 40959,
  js := [(1, 1167), (2, 62), (3, 3)],
  Y := -7872, P := 0, Q := 0 }

def case_256_8_d187_1 : LP := {
  n := 256, M := 65536, xs := evenXs 256 187,
  slo := 65535, shi := 65535,
  js := [(1, 493), (2, 26), (3, 1)],
  Y := -4352, P := 0, Q := 0 }

def case_256_8_d187_2 : LP := {
  n := 256, M := 65536, xs := fullXs 256 187,
  slo := 16383, shi := 16383,
  js := [(1, 1167), (2, 62), (3, 3)],
  Y := -7872, P := 0, Q := 0 }

def cases_256_8_d187 : List LP := [case_256_8_d187_0, case_256_8_d187_1, case_256_8_d187_2]

theorem cell_256_8_d187 : cellOK 256 8 187 cases_256_8_d187 = true := by
  decide +kernel

theorem noCode_256_8_d187 : ∀ h, 8 - 256 / 2 ≤ h → h ≤ 8 → ∀ A, ¬ DelsarteH 256 8 187 h A :=
  cellOK_semantic 256 8 187 cases_256_8_d187 cell_256_8_d187

def case_256_8_d186_0 : LP := {
  n := 256, M := 65536, xs := fullXs 256 186,
  slo := 28671, shi := 40959,
  js := [(1, 2185), (2, 108), (3, 7)],
  Y := -10000, P := 1040, Q := 0 }

def case_256_8_d186_1 : LP := {
  n := 256, M := 65536, xs := evenXs 256 186,
  slo := 65535, shi := 65535,
  js := [(1, 895), (2, 38), (3, 3)],
  Y := -3840, P := 0, Q := 0 }

def case_256_8_d186_2 : LP := {
  n := 256, M := 65536, xs := fullXs 256 186,
  slo := 16383, shi := 16383,
  js := [(1, 1059), (2, 50), (3, 3)],
  Y := -7584, P := 6240, Q := 0 }

def cases_256_8_d186 : List LP := [case_256_8_d186_0, case_256_8_d186_1, case_256_8_d186_2]

theorem cell_256_8_d186 : cellOK 256 8 186 cases_256_8_d186 = true := by
  decide +kernel

theorem noCode_256_8_d186 : ∀ h, 8 - 256 / 2 ≤ h → h ≤ 8 → ∀ A, ¬ DelsarteH 256 8 186 h A :=
  cellOK_semantic 256 8 186 cases_256_8_d186 cell_256_8_d186

/-! Cell [256,9]_4: live d_UB = 186, certified d_UB <= 185 (N1 unconditional). -/
def case_256_9_d186_0 : LP := {
  n := 256, M := 262144, xs := fullXs 256 186,
  slo := 114687, shi := 163839,
  js := [(1, 305), (2, 14), (3, 1)],
  Y := -1280, P := 0, Q := 0 }

def case_256_9_d186_1 : LP := {
  n := 256, M := 262144, xs := evenXs 256 186,
  slo := 262143, shi := 262143,
  js := [(1, 895), (2, 38), (3, 3)],
  Y := -3840, P := 0, Q := 0 }

def case_256_9_d186_2 : LP := {
  n := 256, M := 262144, xs := fullXs 256 186,
  slo := 65535, shi := 65535,
  js := [(1, 305), (2, 14), (3, 1)],
  Y := -1280, P := 0, Q := 0 }

def cases_256_9_d186 : List LP := [case_256_9_d186_0, case_256_9_d186_1, case_256_9_d186_2]

theorem cell_256_9_d186 : cellOK 256 9 186 cases_256_9_d186 = true := by
  decide +kernel

theorem noCode_256_9_d186 : ∀ h, 9 - 256 / 2 ≤ h → h ≤ 9 → ∀ A, ¬ DelsarteH 256 9 186 h A :=
  cellOK_semantic 256 9 186 cases_256_9_d186 cell_256_9_d186

/-! Cell [256,10]_4: live d_UB = 185, certified d_UB <= 184 (N1 unconditional). -/
def case_256_10_d185_0 : LP := {
  n := 256, M := 1048576, xs := fullXs 256 185,
  slo := 458751, shi := 655359,
  js := [(1, 18795), (2, 971), (3, 73), (4, 1)],
  Y := -62400, P := 0, Q := 0 }

def case_256_10_d185_1 : LP := {
  n := 256, M := 1048576, xs := evenXs 256 185,
  slo := 1048575, shi := 1048575,
  js := [(1, 895), (2, 38), (3, 3)],
  Y := -3840, P := 0, Q := 0 }

def case_256_10_d185_2 : LP := {
  n := 256, M := 1048576, xs := fullXs 256 185,
  slo := 262143, shi := 262143,
  js := [(1, 18795), (2, 971), (3, 73), (4, 1)],
  Y := -62400, P := 0, Q := 0 }

def cases_256_10_d185 : List LP := [case_256_10_d185_0, case_256_10_d185_1, case_256_10_d185_2]

theorem cell_256_10_d185 : cellOK 256 10 185 cases_256_10_d185 = true := by
  decide +kernel

theorem noCode_256_10_d185 : ∀ h, 10 - 256 / 2 ≤ h → h ≤ 10 → ∀ A, ¬ DelsarteH 256 10 185 h A :=
  cellOK_semantic 256 10 185 cases_256_10_d185 cell_256_10_d185

/-! Cell [256,11]_4: live d_UB = 184, certified d_UB <= 182 (N1 unconditional). -/
def case_256_11_d184_0 : LP := {
  n := 256, M := 4194304, xs := fullXs 256 184,
  slo := 1835007, shi := 2621439,
  js := [(1, 484545), (2, 32460), (3, 2278), (4, 76), (5, 1)],
  Y := -2115840, P := 0, Q := 0 }

def case_256_11_d184_1 : LP := {
  n := 256, M := 4194304, xs := evenXs 256 184,
  slo := 4194303, shi := 4194303,
  js := [(1, 2500689), (2, 157404), (3, 11626), (4, 388), (5, 5)],
  Y := -10792704, P := 0, Q := 0 }

def case_256_11_d184_2 : LP := {
  n := 256, M := 4194304, xs := fullXs 256 184,
  slo := 1048575, shi := 1048575,
  js := [(1, 309811207), (2, 21547706), (3, 1464700), (4, 47318), (5, 605)],
  Y := -1385716672, P := 106050880, Q := 0 }

def cases_256_11_d184 : List LP := [case_256_11_d184_0, case_256_11_d184_1, case_256_11_d184_2]

theorem cell_256_11_d184 : cellOK 256 11 184 cases_256_11_d184 = true := by
  decide +kernel

theorem noCode_256_11_d184 : ∀ h, 11 - 256 / 2 ≤ h → h ≤ 11 → ∀ A, ¬ DelsarteH 256 11 184 h A :=
  cellOK_semantic 256 11 184 cases_256_11_d184 cell_256_11_d184

def case_256_11_d183_0 : LP := {
  n := 256, M := 4194304, xs := fullXs 256 183,
  slo := 1835007, shi := 2621439,
  js := [(1, 147109), (2, 12448), (3, 850), (4, 40), (5, 1)],
  Y := -865792, P := 0, Q := 0 }

def case_256_11_d183_1 : LP := {
  n := 256, M := 4194304, xs := evenXs 256 183,
  slo := 4194303, shi := 4194303,
  js := [(1, 2500689), (2, 157404), (3, 11626), (4, 388), (5, 5)],
  Y := -10792704, P := 0, Q := 0 }

def case_256_11_d183_2 : LP := {
  n := 256, M := 4194304, xs := fullXs 256 183,
  slo := 1048575, shi := 1048575,
  js := [(1, 31630171), (2, 2624330), (3, 181380), (4, 8742), (5, 225)],
  Y := -197068992, P := 8330816, Q := 0 }

def cases_256_11_d183 : List LP := [case_256_11_d183_0, case_256_11_d183_1, case_256_11_d183_2]

theorem cell_256_11_d183 : cellOK 256 11 183 cases_256_11_d183 = true := by
  decide +kernel

theorem noCode_256_11_d183 : ∀ h, 11 - 256 / 2 ≤ h → h ≤ 11 → ∀ A, ¬ DelsarteH 256 11 183 h A :=
  cellOK_semantic 256 11 183 cases_256_11_d183 cell_256_11_d183

/-! Cell [256,12]_4: live d_UB = 182, certified d_UB <= 180 (N1 unconditional). -/
def case_256_12_d182_0 : LP := {
  n := 256, M := 16777216, xs := fullXs 256 182,
  slo := 7340031, shi := 10485759,
  js := [(1, 373037), (2, 33332), (3, 2518), (4, 132), (5, 5)],
  Y := -2226944, P := 0, Q := 0 }

def case_256_12_d182_1 : LP := {
  n := 256, M := 16777216, xs := evenXs 256 182,
  slo := 16777215, shi := 16777215,
  js := [(1, 78853), (2, 7204), (3, 538), (4, 28), (5, 1)],
  Y := -461056, P := 0, Q := 0 }

def case_256_12_d182_2 : LP := {
  n := 256, M := 16777216, xs := fullXs 256 182,
  slo := 4194303, shi := 4194303,
  js := [(1, 373037), (2, 33332), (3, 2518), (4, 132), (5, 5)],
  Y := -2226944, P := 0, Q := 0 }

def cases_256_12_d182 : List LP := [case_256_12_d182_0, case_256_12_d182_1, case_256_12_d182_2]

theorem cell_256_12_d182 : cellOK 256 12 182 cases_256_12_d182 = true := by
  decide +kernel

theorem noCode_256_12_d182 : ∀ h, 12 - 256 / 2 ≤ h → h ≤ 12 → ∀ A, ¬ DelsarteH 256 12 182 h A :=
  cellOK_semantic 256 12 182 cases_256_12_d182 cell_256_12_d182

def case_256_12_d181_0 : LP := {
  n := 256, M := 16777216, xs := fullXs 256 181,
  slo := 7340031, shi := 10485759,
  js := [(1, 716555), (2, 64328), (3, 5694), (4, 288), (5, 15)],
  Y := -3330560, P := 0, Q := 0 }

def case_256_12_d181_1 : LP := {
  n := 256, M := 16777216, xs := evenXs 256 181,
  slo := 16777215, shi := 16777215,
  js := [(1, 78853), (2, 7204), (3, 538), (4, 28), (5, 1)],
  Y := -461056, P := 0, Q := 0 }

def case_256_12_d181_2 : LP := {
  n := 256, M := 16777216, xs := fullXs 256 181,
  slo := 4194303, shi := 4194303,
  js := [(1, 716555), (2, 64328), (3, 5694), (4, 288), (5, 15)],
  Y := -3330560, P := 0, Q := 0 }

def cases_256_12_d181 : List LP := [case_256_12_d181_0, case_256_12_d181_1, case_256_12_d181_2]

theorem cell_256_12_d181 : cellOK 256 12 181 cases_256_12_d181 = true := by
  decide +kernel

theorem noCode_256_12_d181 : ∀ h, 12 - 256 / 2 ≤ h → h ≤ 12 → ∀ A, ¬ DelsarteH 256 12 181 h A :=
  cellOK_semantic 256 12 181 cases_256_12_d181 cell_256_12_d181

/-! Cell [256,13]_4: live d_UB = 181, certified d_UB <= 179 (N1 unconditional). -/
def case_256_13_d181_0 : LP := {
  n := 256, M := 67108864, xs := fullXs 256 181,
  slo := 29360127, shi := 41943039,
  js := [(1, 716555), (2, 64328), (3, 5694), (4, 288), (5, 15)],
  Y := -3330560, P := 0, Q := 0 }

def case_256_13_d181_1 : LP := {
  n := 256, M := 67108864, xs := evenXs 256 181,
  slo := 67108863, shi := 67108863,
  js := [(1, 78853), (2, 7204), (3, 538), (4, 28), (5, 1)],
  Y := -461056, P := 0, Q := 0 }

def case_256_13_d181_2 : LP := {
  n := 256, M := 67108864, xs := fullXs 256 181,
  slo := 16777215, shi := 16777215,
  js := [(1, 716555), (2, 64328), (3, 5694), (4, 288), (5, 15)],
  Y := -3330560, P := 0, Q := 0 }

def cases_256_13_d181 : List LP := [case_256_13_d181_0, case_256_13_d181_1, case_256_13_d181_2]

theorem cell_256_13_d181 : cellOK 256 13 181 cases_256_13_d181 = true := by
  decide +kernel

theorem noCode_256_13_d181 : ∀ h, 13 - 256 / 2 ≤ h → h ≤ 13 → ∀ A, ¬ DelsarteH 256 13 181 h A :=
  cellOK_semantic 256 13 181 cases_256_13_d181 cell_256_13_d181

def case_256_13_d180_0 : LP := {
  n := 256, M := 67108864, xs := fullXs 256 180,
  slo := 29360127, shi := 41943039,
  js := [(1, 169373), (2, 13268), (3, 1542), (4, 68), (5, 5)],
  Y := -350976, P := 0, Q := 0 }

def case_256_13_d180_1 : LP := {
  n := 256, M := 67108864, xs := evenXs 256 180,
  slo := 67108863, shi := 67108863,
  js := [(1, 529475), (2, 49444), (3, 4974), (4, 252), (5, 15)],
  Y := -1102080, P := 0, Q := 0 }

def case_256_13_d180_2 : LP := {
  n := 256, M := 67108864, xs := fullXs 256 180,
  slo := 16777215, shi := 16777215,
  js := [(1, 102169), (2, 8134), (3, 900), (4, 42), (5, 3)],
  Y := -248896, P := 45760, Q := 0 }

def cases_256_13_d180 : List LP := [case_256_13_d180_0, case_256_13_d180_1, case_256_13_d180_2]

theorem cell_256_13_d180 : cellOK 256 13 180 cases_256_13_d180 = true := by
  decide +kernel

theorem noCode_256_13_d180 : ∀ h, 13 - 256 / 2 ≤ h → h ≤ 13 → ∀ A, ¬ DelsarteH 256 13 180 h A :=
  cellOK_semantic 256 13 180 cases_256_13_d180 cell_256_13_d180

/-! Cell [256,14]_4: live d_UB = 180, certified d_UB <= 178 (N1 unconditional). -/
def case_256_14_d180_0 : LP := {
  n := 256, M := 268435456, xs := fullXs 256 180,
  slo := 117440511, shi := 167772159,
  js := [(1, 169373), (2, 13268), (3, 1542), (4, 68), (5, 5)],
  Y := -350976, P := 0, Q := 0 }

def case_256_14_d180_1 : LP := {
  n := 256, M := 268435456, xs := evenXs 256 180,
  slo := 268435455, shi := 268435455,
  js := [(1, 529475), (2, 49444), (3, 4974), (4, 252), (5, 15)],
  Y := -1102080, P := 0, Q := 0 }

def case_256_14_d180_2 : LP := {
  n := 256, M := 268435456, xs := fullXs 256 180,
  slo := 67108863, shi := 67108863,
  js := [(1, 169373), (2, 13268), (3, 1542), (4, 68), (5, 5)],
  Y := -350976, P := 0, Q := 0 }

def cases_256_14_d180 : List LP := [case_256_14_d180_0, case_256_14_d180_1, case_256_14_d180_2]

theorem cell_256_14_d180 : cellOK 256 14 180 cases_256_14_d180 = true := by
  decide +kernel

theorem noCode_256_14_d180 : ∀ h, 14 - 256 / 2 ≤ h → h ≤ 14 → ∀ A, ¬ DelsarteH 256 14 180 h A :=
  cellOK_semantic 256 14 180 cases_256_14_d180 cell_256_14_d180

def case_256_14_d179_0 : LP := {
  n := 256, M := 268435456, xs := fullXs 256 179,
  slo := 117440511, shi := 167772159,
  js := [(1, 3723127443), (2, 298822727), (3, 36756258), (4, 1975386), (5, 145755), (6, 2799)],
  Y := -5776331904, P := 0, Q := 1718068352 }

def case_256_14_d179_1 : LP := {
  n := 256, M := 268435456, xs := evenXs 256 179,
  slo := 268435455, shi := 268435455,
  js := [(1, 529475), (2, 49444), (3, 4974), (4, 252), (5, 15)],
  Y := -1102080, P := 0, Q := 0 }

def case_256_14_d179_2 : LP := {
  n := 256, M := 268435456, xs := fullXs 256 179,
  slo := 67108863, shi := 67108863,
  js := [(1, 3723127443), (2, 298822727), (3, 36756258), (4, 1975386), (5, 145755), (6, 2799)],
  Y := -5776331904, P := 0, Q := 1718068352 }

def cases_256_14_d179 : List LP := [case_256_14_d179_0, case_256_14_d179_1, case_256_14_d179_2]

theorem cell_256_14_d179 : cellOK 256 14 179 cases_256_14_d179 = true := by
  decide +kernel

theorem noCode_256_14_d179 : ∀ h, 14 - 256 / 2 ≤ h → h ≤ 14 → ∀ A, ¬ DelsarteH 256 14 179 h A :=
  cellOK_semantic 256 14 179 cases_256_14_d179 cell_256_14_d179

/-! Cell [256,15]_4: live d_UB = 178, certified d_UB <= 177 (N1 unconditional). -/
def case_256_15_d178_0 : LP := {
  n := 256, M := 1073741824, xs := fullXs 256 178,
  slo := 469762047, shi := 671088639,
  js := [(1, 788959071), (2, 88705718), (3, 8972529), (4, 723252), (5, 48081), (6, 2358), (7, 63)],
  Y := -3735597312, P := 0, Q := 0 }

def case_256_15_d178_1 : LP := {
  n := 256, M := 1073741824, xs := evenXs 256 178,
  slo := 1073741823, shi := 1073741823,
  js := [(1, 3656319623), (2, 399538370), (3, 40541325), (4, 3287916), (5, 222225), (6, 11250), (7, 315)],
  Y := -18668900096, P := 0, Q := 0 }

def case_256_15_d178_2 : LP := {
  n := 256, M := 1073741824, xs := fullXs 256 178,
  slo := 268435455, shi := 268435455,
  js := [(1, 2793504953623175), (2, 321474453944314), (3, 32471561263317), (4, 2599751505084), (5, 170128774305), (6, 8076471210), (7, 203714595)],
  Y := -13084413229367040, P := 1051318988262400, Q := 0 }

def cases_256_15_d178 : List LP := [case_256_15_d178_0, case_256_15_d178_1, case_256_15_d178_2]

theorem cell_256_15_d178 : cellOK 256 15 178 cases_256_15_d178 = true := by
  decide +kernel

theorem noCode_256_15_d178 : ∀ h, 15 - 256 / 2 ≤ h → h ≤ 15 → ∀ A, ¬ DelsarteH 256 15 178 h A :=
  cellOK_semantic 256 15 178 cases_256_15_d178 cell_256_15_d178

/-! Cell [256,16]_4: live d_UB = 177, certified d_UB <= 175 (N1 unconditional). -/
def case_256_16_d177_0 : LP := {
  n := 256, M := 4294967296, xs := fullXs 256 177,
  slo := 1879048191, shi := 2684354559,
  js := [(1, 37555035), (2, 4529490), (3, 488817), (4, 41580), (5, 3149), (6, 162), (7, 7)],
  Y := -184262400, P := 0, Q := 0 }

def case_256_16_d177_1 : LP := {
  n := 256, M := 4294967296, xs := evenXs 256 177,
  slo := 4294967295, shi := 4294967295,
  js := [(1, 3656319623), (2, 399538370), (3, 40541325), (4, 3287916), (5, 222225), (6, 11250), (7, 315)],
  Y := -18668900096, P := 0, Q := 0 }

def case_256_16_d177_2 : LP := {
  n := 256, M := 4294967296, xs := fullXs 256 177,
  slo := 1073741823, shi := 1073741823,
  js := [(1, 37555035), (2, 4529490), (3, 488817), (4, 41580), (5, 3149), (6, 162), (7, 7)],
  Y := -184262400, P := 0, Q := 0 }

def cases_256_16_d177 : List LP := [case_256_16_d177_0, case_256_16_d177_1, case_256_16_d177_2]

theorem cell_256_16_d177 : cellOK 256 16 177 cases_256_16_d177 = true := by
  decide +kernel

theorem noCode_256_16_d177 : ∀ h, 16 - 256 / 2 ≤ h → h ≤ 16 → ∀ A, ¬ DelsarteH 256 16 177 h A :=
  cellOK_semantic 256 16 177 cases_256_16_d177 cell_256_16_d177

def case_256_16_d176_0 : LP := {
  n := 256, M := 4294967296, xs := fullXs 256 176,
  slo := 1879048191, shi := 2684354559,
  js := [(1, 336645849), (2, 38885802), (3, 4871815), (4, 403276), (5, 36055), (6, 1770), (7, 105)],
  Y := -1136250624, P := 0, Q := 0 }

def case_256_16_d176_1 : LP := {
  n := 256, M := 4294967296, xs := evenXs 256 176,
  slo := 4294967295, shi := 4294967295,
  js := [(1, 110098695), (2, 12220010), (3, 1521813), (4, 126844), (5, 11425), (6, 570), (7, 35)],
  Y := -399225600, P := 0, Q := 0 }

def case_256_16_d176_2 : LP := {
  n := 256, M := 4294967296, xs := fullXs 256 176,
  slo := 1073741823, shi := 1073741823,
  js := [(1, 12045671355), (2, 1440687030), (3, 178632709), (4, 14911012), (5, 1309765), (6, 64710), (7, 3675)],
  Y := -41862768384, P := 2962358784, Q := 0 }

def cases_256_16_d176 : List LP := [case_256_16_d176_0, case_256_16_d176_1, case_256_16_d176_2]

theorem cell_256_16_d176 : cellOK 256 16 176 cases_256_16_d176 = true := by
  decide +kernel

theorem noCode_256_16_d176 : ∀ h, 16 - 256 / 2 ≤ h → h ≤ 16 → ∀ A, ¬ DelsarteH 256 16 176 h A :=
  cellOK_semantic 256 16 176 cases_256_16_d176 cell_256_16_d176

/-! Cell [256,17]_4: live d_UB = 176, certified d_UB <= 175 (N1 unconditional). -/
def case_256_17_d176_0 : LP := {
  n := 256, M := 17179869184, xs := fullXs 256 176,
  slo := 7516192767, shi := 10737418239,
  js := [(1, 336645849), (2, 38885802), (3, 4871815), (4, 403276), (5, 36055), (6, 1770), (7, 105)],
  Y := -1136250624, P := 0, Q := 0 }

def case_256_17_d176_1 : LP := {
  n := 256, M := 17179869184, xs := evenXs 256 176,
  slo := 17179869183, shi := 17179869183,
  js := [(1, 110098695), (2, 12220010), (3, 1521813), (4, 126844), (5, 11425), (6, 570), (7, 35)],
  Y := -399225600, P := 0, Q := 0 }

def case_256_17_d176_2 : LP := {
  n := 256, M := 17179869184, xs := fullXs 256 176,
  slo := 4294967295, shi := 4294967295,
  js := [(1, 336645849), (2, 38885802), (3, 4871815), (4, 403276), (5, 36055), (6, 1770), (7, 105)],
  Y := -1136250624, P := 0, Q := 0 }

def cases_256_17_d176 : List LP := [case_256_17_d176_0, case_256_17_d176_1, case_256_17_d176_2]

theorem cell_256_17_d176 : cellOK 256 17 176 cases_256_17_d176 = true := by
  decide +kernel

theorem noCode_256_17_d176 : ∀ h, 17 - 256 / 2 ≤ h → h ≤ 17 → ∀ A, ¬ DelsarteH 256 17 176 h A :=
  cellOK_semantic 256 17 176 cases_256_17_d176 cell_256_17_d176

/-! Cell [256,18]_4: live d_UB = 175, certified d_UB <= 174 (N1 unconditional). -/
def case_256_18_d175_0 : LP := {
  n := 256, M := 68719476736, xs := fullXs 256 175,
  slo := 30064771071, shi := 42949672959,
  js := [(1, 9591052095), (2, 1154384099), (3, 154072791), (4, 13801731), (5, 1305205), (6, 77745), (7, 4725), (8, 105)],
  Y := -25587352800, P := 0, Q := 0 }

def case_256_18_d175_1 : LP := {
  n := 256, M := 68719476736, xs := evenXs 256 175,
  slo := 68719476735, shi := 68719476735,
  js := [(1, 110098695), (2, 12220010), (3, 1521813), (4, 126844), (5, 11425), (6, 570), (7, 35)],
  Y := -399225600, P := 0, Q := 0 }

def case_256_18_d175_2 : LP := {
  n := 256, M := 68719476736, xs := fullXs 256 175,
  slo := 17179869183, shi := 17179869183,
  js := [(1, 9591052095), (2, 1154384099), (3, 154072791), (4, 13801731), (5, 1305205), (6, 77745), (7, 4725), (8, 105)],
  Y := -25587352800, P := 0, Q := 0 }

def cases_256_18_d175 : List LP := [case_256_18_d175_0, case_256_18_d175_1, case_256_18_d175_2]

theorem cell_256_18_d175 : cellOK 256 18 175 cases_256_18_d175 = true := by
  decide +kernel

theorem noCode_256_18_d175 : ∀ h, 18 - 256 / 2 ≤ h → h ≤ 18 → ∀ A, ¬ DelsarteH 256 18 175 h A :=
  cellOK_semantic 256 18 175 cases_256_18_d175 cell_256_18_d175

/-! Cell [256,19]_4: live d_UB = 174, certified d_UB <= 172 (N1 unconditional). -/
def case_256_19_d174_0 : LP := {
  n := 256, M := 274877906944, xs := fullXs 256 174,
  slo := 120259084287, shi := 171798691839,
  js := [(1, 348804711235), (2, 47710880648), (3, 6225545676), (4, 645794376), (5, 61469370), (6, 4701720), (7, 297500), (8, 13720), (9, 315)],
  Y := -1323532504320, P := 0, Q := 0 }

def case_256_19_d174_1 : LP := {
  n := 256, M := 274877906944, xs := evenXs 256 174,
  slo := 274877906943, shi := 274877906943,
  js := [(1, 45604473711), (2, 6003463896), (3, 777500024), (4, 80519072), (5, 7701510), (6, 584440), (7, 37520), (8, 1680), (9, 35)],
  Y := -163526212096, P := 0, Q := 0 }

def case_256_19_d174_2 : LP := {
  n := 256, M := 274877906944, xs := fullXs 256 174,
  slo := 68719476735, shi := 68719476735,
  js := [(1, 348804711235), (2, 47710880648), (3, 6225545676), (4, 645794376), (5, 61469370), (6, 4701720), (7, 297500), (8, 13720), (9, 315)],
  Y := -1323532504320, P := 0, Q := 0 }

def cases_256_19_d174 : List LP := [case_256_19_d174_0, case_256_19_d174_1, case_256_19_d174_2]

theorem cell_256_19_d174 : cellOK 256 19 174 cases_256_19_d174 = true := by
  decide +kernel

theorem noCode_256_19_d174 : ∀ h, 19 - 256 / 2 ≤ h → h ≤ 19 → ∀ A, ¬ DelsarteH 256 19 174 h A :=
  cellOK_semantic 256 19 174 cases_256_19_d174 cell_256_19_d174

def case_256_19_d173_0 : LP := {
  n := 256, M := 274877906944, xs := fullXs 256 173,
  slo := 120259084287, shi := 171798691839,
  js := [(1, 331591193213), (2, 49198250612), (3, 6531176344), (4, 734086612), (5, 73968490), (6, 6183420), (7, 448560), (8, 23100), (9, 945)],
  Y := -1422002454656, P := 0, Q := 0 }

def case_256_19_d173_1 : LP := {
  n := 256, M := 274877906944, xs := evenXs 256 173,
  slo := 274877906943, shi := 274877906943,
  js := [(1, 45604473711), (2, 6003463896), (3, 777500024), (4, 80519072), (5, 7701510), (6, 584440), (7, 37520), (8, 1680), (9, 35)],
  Y := -163526212096, P := 0, Q := 0 }

def case_256_19_d173_2 : LP := {
  n := 256, M := 274877906944, xs := fullXs 256 173,
  slo := 68719476735, shi := 68719476735,
  js := [(1, 4679970318538), (2, 699247204283), (3, 92362913159), (4, 10403249499), (5, 1040856955), (6, 87354505), (7, 6230525), (8, 322785), (9, 12375)],
  Y := -19808975833056, P := 1407445298688, Q := 0 }

def cases_256_19_d173 : List LP := [case_256_19_d173_0, case_256_19_d173_1, case_256_19_d173_2]

theorem cell_256_19_d173 : cellOK 256 19 173 cases_256_19_d173 = true := by
  decide +kernel

theorem noCode_256_19_d173 : ∀ h, 19 - 256 / 2 ≤ h → h ≤ 19 → ∀ A, ¬ DelsarteH 256 19 173 h A :=
  cellOK_semantic 256 19 173 cases_256_19_d173 cell_256_19_d173

/-! Cell [256,20]_4: live d_UB = 173, certified d_UB <= 171 (N1 unconditional). -/
def case_256_20_d173_0 : LP := {
  n := 256, M := 1099511627776, xs := fullXs 256 173,
  slo := 481036337151, shi := 687194767359,
  js := [(1, 331591193213), (2, 49198250612), (3, 6531176344), (4, 734086612), (5, 73968490), (6, 6183420), (7, 448560), (8, 23100), (9, 945)],
  Y := -1422002454656, P := 0, Q := 0 }

def case_256_20_d173_1 : LP := {
  n := 256, M := 1099511627776, xs := evenXs 256 173,
  slo := 1099511627775, shi := 1099511627775,
  js := [(1, 45604473711), (2, 6003463896), (3, 777500024), (4, 80519072), (5, 7701510), (6, 584440), (7, 37520), (8, 1680), (9, 35)],
  Y := -163526212096, P := 0, Q := 0 }

def case_256_20_d173_2 : LP := {
  n := 256, M := 1099511627776, xs := fullXs 256 173,
  slo := 274877906943, shi := 274877906943,
  js := [(1, 331591193213), (2, 49198250612), (3, 6531176344), (4, 734086612), (5, 73968490), (6, 6183420), (7, 448560), (8, 23100), (9, 945)],
  Y := -1422002454656, P := 0, Q := 0 }

def cases_256_20_d173 : List LP := [case_256_20_d173_0, case_256_20_d173_1, case_256_20_d173_2]

theorem cell_256_20_d173 : cellOK 256 20 173 cases_256_20_d173 = true := by
  decide +kernel

theorem noCode_256_20_d173 : ∀ h, 20 - 256 / 2 ≤ h → h ≤ 20 → ∀ A, ¬ DelsarteH 256 20 173 h A :=
  cellOK_semantic 256 20 173 cases_256_20_d173 cell_256_20_d173

def case_256_20_d172_0 : LP := {
  n := 256, M := 1099511627776, xs := fullXs 256 172,
  slo := 481036337151, shi := 687194767359,
  js := [(1, 8079926757), (2, 1125299304), (3, 167510292), (4, 18315240), (5, 2110710), (6, 173880), (7, 15300), (8, 760), (9, 45)],
  Y := -25549930752, P := 0, Q := 0 }

def case_256_20_d172_1 : LP := {
  n := 256, M := 1099511627776, xs := evenXs 256 172,
  slo := 1099511627775, shi := 1099511627775,
  js := [(1, 2909394371), (2, 431827088), (3, 63085136), (4, 7059512), (5, 793670), (6, 66080), (7, 5560), (8, 280), (9, 15)],
  Y := -9545476352, P := 0, Q := 0 }

def case_256_20_d172_2 : LP := {
  n := 256, M := 1099511627776, xs := fullXs 256 172,
  slo := 274877906943, shi := 274877906943,
  js := [(1, 8079926757), (2, 1125299304), (3, 167510292), (4, 18315240), (5, 2110710), (6, 173880), (7, 15300), (8, 760), (9, 45)],
  Y := -25549930752, P := 0, Q := 0 }

def cases_256_20_d172 : List LP := [case_256_20_d172_0, case_256_20_d172_1, case_256_20_d172_2]

theorem cell_256_20_d172 : cellOK 256 20 172 cases_256_20_d172 = true := by
  decide +kernel

theorem noCode_256_20_d172 : ∀ h, 20 - 256 / 2 ≤ h → h ≤ 20 → ∀ A, ¬ DelsarteH 256 20 172 h A :=
  cellOK_semantic 256 20 172 cases_256_20_d172 cell_256_20_d172
/-! Supplementary cell [197,7]_4 at d = 144: independent confirmation
of the LIVE upper bound d_UB = 143 (NOT an improvement over the live
table; the live bound already excludes d = 144). -/
def case_197_7_d144_0 : LP := {
  n := 197, M := 16384, xs := evenXs 197 144,
  slo := 16383, shi := 16383,
  js := [(1, 1066), (2, 65), (3, 3)],
  Y := -7878, P := 0, Q := 0 }

def case_197_7_d144_1 : LP := {
  n := 197, M := 16384, xs := fullXs 197 144,
  slo := 4095, shi := 4095,
  js := [(1, 1338), (2, 77), (3, 3)],
  Y := -12414, P := 6240, Q := 0 }

def case_197_7_d144_2 : LP := {
  n := 197, M := 16384, xs := fullXs 197 144,
  slo := 7167, shi := 10239,
  js := [(1, 1338), (2, 77), (3, 3)],
  Y := -12414, P := 6240, Q := 0 }

def cases_197_7_d144 : List LP := [case_197_7_d144_0, case_197_7_d144_1, case_197_7_d144_2]

theorem cell_197_7_d144 : cellOK 197 7 144 cases_197_7_d144 = true := by
  decide +kernel

theorem noCode_197_7_d144 : ∀ h, 7 - 197 / 2 ≤ h → h ≤ 7 → ∀ A, ¬ DelsarteH 197 7 144 h A :=
  cellOK_semantic 197 7 144 cases_197_7_d144 cell_197_7_d144
