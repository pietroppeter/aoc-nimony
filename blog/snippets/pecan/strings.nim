import std/[syncio, pecan]

echo show(anyChar, "123")
echo show(alpha, "Foo123! bar")
echo show(alphas, "Foo123! bar")
echo show(word, "Foo123! bar")
echo show(token, "Foo123! bar")
echo show(many(charRange('a', 'd')), "abcdefg")
