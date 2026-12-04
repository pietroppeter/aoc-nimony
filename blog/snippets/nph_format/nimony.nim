type
  Shape = ref object
    case
    of Circle: r:float
    of Rect: w,h:float
  HasArea = concept
    proc area(s:Self):float
  Solid = concept of HasArea, Comparable

proc area(s:Shape):float=
  case s
  of Circle(r): 3.14*r*r
  of Rect(w,h): w*h

let (lo,hi):(int,int)=(1,10)
