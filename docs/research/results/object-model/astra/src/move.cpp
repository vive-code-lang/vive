#include <cassert>
#include <cstdio>
#include <utility>
struct Owner {
    static int moves,drops;
    Owner()=default;
    Owner(const Owner&)=delete;
    Owner(Owner&&) { ++moves; }
    ~Owner() { ++drops; }
};
int Owner::moves=0; int Owner::drops=0;
int main() {
    { Owner x; (void)std::move(x); assert(Owner::moves==0);
      Owner y(std::move(x)); assert(Owner::moves==1); }
    assert(Owner::drops==2);
    std::printf("std::move alone constructors=0; move construction=1; destructors=2\n");
}
