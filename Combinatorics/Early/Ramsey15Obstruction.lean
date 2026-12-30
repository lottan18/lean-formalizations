import Early.Ramsey15Input
import Early.Ramsey15Steps

open Early.Ramsey.RUP
namespace Early.Ramsey.FKR.Fifteen

theorem no_fixed {c : Paint} (hc : Fixed c) : False :=
  contradiction (dual c) (before hc)

end Early.Ramsey.FKR.Fifteen
