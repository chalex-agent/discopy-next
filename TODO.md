> @amp Check the benchmark comparison on main for regressions from #679

- [x] Find which change of #679 makes the two k-fold tensor cases of Diagram some 25 to 33% slower on main (benchmark run of d2c72dc30)
- [x] Take the cast of types out of the path of a layer whose types are of its level already, and measure it against the commit before #679
