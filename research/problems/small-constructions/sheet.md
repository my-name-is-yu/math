# Reconstructing a Lattice from Triangle Adjacency

## Procedure for Recovering Directions from Triangles

1. Enumerate the triangles of $H$ and join those that share an edge. Find a spanning component with two faces incident to each edge and six directions at each vertex.
2. Starting from one face, use parallelograms to transport directions across shared edges. Rule out inconsistencies in the recovered directions, and verify on the input that the two permutations commute, that they act transitively, and that triangles of both orientations are present.
3. If the order is prime, one of the permutations gives a cyclic ordering of all vertices. Tile this ordering with the three-point pattern, output a coloring of all vertices using $\lceil n/3\rceil$ colors, and verify optimality by checking that $K_4$ is absent.
