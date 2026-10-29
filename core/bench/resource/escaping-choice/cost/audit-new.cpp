// Let the linker observe the ordinary C++ allocation in the untimed audit.
#include <cstdlib>
#include <new>

void *operator new(std::size_t size) {
    if (void *p = std::malloc(size)) return p;
    throw std::bad_alloc();
}
void operator delete(void *p) noexcept { std::free(p); }
void operator delete(void *p, std::size_t) noexcept { std::free(p); }

