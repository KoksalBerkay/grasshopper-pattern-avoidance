# Binary and simultaneous ternary avoidance of grasshopper patterns

**Köksal Berkay Denktaş** · [ORCID 0009-0008-9261-1007](https://orcid.org/0009-0008-9261-1007)

[Manuscript PDF](paper/Denktas%20-%20Binary%20and%20simultaneous%20ternary%20avoidance%20of%20grasshopper%20patterns.pdf) · [LaTeX source](paper/paper.tex) · [Citation metadata](CITATION.cff)

[Zenodo preprint · DOI 10.5281/zenodo.25361363](https://doi.org/10.5281/zenodo.25361363)

A reader can jump forward by any distance from 1 to j. If the text may
depend on the pattern, two symbols suffice for every pattern on at most k
variables of length at least (12j(j+1))^k. If a single infinite word has
to work for all long two-variable patterns, three symbols are necessary
and sufficient. The displayed ternary word avoids every such pattern
of length at least 3j+1.

The paper answers Problem 23 and Conjecture 26 of Dębski, Pastwa, and
Węsek. [Original paper](https://doi.org/10.37236/6210).

## Verify the results

The projects use Lean 4.36.0 and its bundled standard library. With the
toolchain selected by Elan, run:

~~~sh
./check.sh
python3 demo.py
~~~

| Lean file | Main declarations |
| --- | --- |
| [BinaryGrasshopper.lean](BinaryGrasshopper.lean) | `labelled_avoidance`, `problem23` |
| [Grasshopper.lean](Grasshopper.lean) | `infinite_solution`, `conjecture_26`, `sharp_here` |

The archived reports for each original Lean development are
[verification-binary.txt](verification-binary.txt) and
[verification-ternary.txt](verification-ternary.txt).
The Python demo reproduces the binary decoder example and exercises it
on generated readings.

## Build the manuscript

Run `pdflatex -halt-on-error paper.tex` twice inside `paper/`. The paper uses AMS-LaTeX,
Latin Modern, geometry, booktabs, and hyperref.

Original materials are licensed under
[Creative Commons Attribution 4.0 International](LICENSE).
