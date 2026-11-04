#include <stdint.h>
static const uint64_t *retained;
uint64_t public_ref_add(const uint64_t *a,const uint64_t *b) { return *a+*b; }
int public_identity(const uint64_t *a,const uint64_t *expected) { return a==expected; }
void retain_caller_address(const uint64_t *a) { retained=a; }
uint64_t read_retained(void) { return *retained; }
void clear_retained(void) { retained=0; }
uint64_t call_unknown(uint64_t (*f)(const uint64_t *, const uint64_t *),const uint64_t *a,const uint64_t *b) { return f(a,b); }
