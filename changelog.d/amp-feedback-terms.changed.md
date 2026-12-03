`U.trace(lambda w: e)` binds `w : U` only, a delayed state being bound by `U.feedback`, and a
functor into a category with no trace, e.g. streams, raises a message saying so on a `Trace`
rather than a `TypeError` (#843).
