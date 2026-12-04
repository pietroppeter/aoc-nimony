import std/[syncio, pecan]

const packets = "[3,1,4,1,5]\n[3,1,4,2]\n\n[[9],[2,6,5]]\n[[3],5]\n\n[8]\n[[9,7,[9]]]"
echo show(rows("[" *> arraySep(integer, ",") <* "]", nl, nl + nl), packets)
