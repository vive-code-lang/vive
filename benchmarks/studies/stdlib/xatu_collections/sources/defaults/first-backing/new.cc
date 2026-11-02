#include <cstddef>
#include <new>
extern "C" void *observed_malloc(std::size_t);
extern "C" void observed_free(void *);
void *operator new(std::size_t size) {
    if (void *p = observed_malloc(size)) return p;
    throw std::bad_alloc();
}
void operator delete(void *p) noexcept { observed_free(p); }
void operator delete(void *p, std::size_t) noexcept { observed_free(p); }
