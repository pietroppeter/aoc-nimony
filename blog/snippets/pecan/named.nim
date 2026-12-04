import std/[syncio, pecan]

let field = alphas *> "=" *> integer
echo show(arraySep(field, ws), "first=88 second=0 third=-10")
