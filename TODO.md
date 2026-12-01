> toumix, verbatim, in order:
>
> > one thing i noticed throughout the discopy docs and tests: agents don't follow the convention that types have upper case letters and boxes lower case, let's fix it in the existing code and add it in the STYLE.md
>
> > grammar types get upper case too / go double quotes / yes spell out the functors, categories and transformation conventions too / every spelling goes British / docstring numpy style
>
> > types are built with tensor, the multiple args constructor doesn't generalise well to 2-categories
>
> > yeah let's deprecate it map(Ty, "XY") is a better shortcut anyway
>
> > ah yes lists of objects is fine actually forget what i say no deprecation

- [x] discopy/cat.py and test/cat.py: upper-case objects named after their labels, map(Ob, ...) to declare several, double quotes; doctest outputs follow
