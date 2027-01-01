# A subplane test for GF(9)

Use [the plane proof](../witnesses/PLANE.md) to replace zero columns and pass to points. At n=20 or 21 a line cap of three forces simple points since n+18>30. Define deficit as three minus intersection size.

At length 20 each selected point has incident deficit sum one, hence one bisecant and nine trisecants. There are ten bisecants. At each of the other 71 points the sum is ten. Lines are empty, bi- or trisecants, so the number of incident bisecants is 1+3u for some integer u from 0 to 3. There are 80 external incidences with bisecants, hence the u sum to three. Every pair of bisecants meets outside, so the sum of binom(1+3u,2) is 45. Splitting a positive u into two positive parts strictly decreases this sum, since the cross term is nine times their product. Thus a single point has u=3. Adding it gives a 21-set with the same cap.

At length 21 the deficit sum at selected points is zero, so every line meets the set in zero or three points. Choose a trisecant as infinity. A linear change on its two coordinates sends its three selected directions to vertical, horizontal and slope one. Take representatives for two as basis and rescale them by the two nonzero coefficients of the third. In the affine part each line of these directions contains exactly two selected points. Translate and scale both axes by the same nonzero scalar to make the two points in row x=0 equal to (0,0),(0,1). All other directions have line counts zero or three.

For each nonzero scalar u and each translate of the square u GF(3) × u GF(3), the nine points with the four prime-field directions are a Baer subplane. In homogeneous coordinates it is a projective image of PG(2,3). Its 13 extended lines cover each subplane point four times and each other point once. Indeed, two distinct extended lines already intersect inside the subplane. The 13·6 remaining incidences cover all 78 other points. If the subplane has s selected points, the 13 lines contain 21+3s incidences, at most 39. Three of the s lie at infinity, so each such affine square has **at most three** selected points. The four scalars 1, i, 1+i, 2+i modulo sign exhaust the cosets of the nonzero prime-field scalars, with i²=−1.

The checker enumerates the unordered pair in each remaining vertical row. It prunes any line or square above capacity. At slopes other than zero and one, bringing the occupied lines up to three must fit into the remaining point count, and a line can receive at most one more point per remaining row. Exhausting this tree with no completed assignment proves nonexistence.

For the count at each successive row depth use the following reproducible comparison from the study root.

```sh
python3 -I -B -c 'import runpy; b=runpy.run_path("verify_grand_slam_duals.py")["baer"]; print(b(), b(9))'
```

The two lists are `[1,1,33,747,13176,60765,28,0,0,0]` and `[1,1,36,1060,17532,76898,28,0,0,0]`. With the square capacity relaxed to nine, full geometric enumeration still proves nonexistence. The subplanes reduce the size of the search. The strict separation in the main report compares geometric enumeration with the single-center split moment relaxation.
