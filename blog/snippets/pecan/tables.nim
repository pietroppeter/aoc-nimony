import std/[syncio, pecan]

echo show(rows(integer, spaces, nl), "1 2 3 4 5\n0 1 2 3 4\n4 5 6 1 2")
echo show(columns(integer, spaces, nl), "1 2 3\n4 5 6")
echo show(rowsPadded(integer, spaces, nl, 0), "1 2 3\n4")
