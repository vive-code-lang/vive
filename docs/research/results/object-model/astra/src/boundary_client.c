#include <assert.h>
#include <stdint.h>
#include <stdio.h>
uint64_t public_ref_add(const uint64_t *,const uint64_t *);
int public_identity(const uint64_t *,const uint64_t *);
void retain_caller_address(const uint64_t *);
uint64_t read_retained(void);
void clear_retained(void);
uint64_t call_unknown(uint64_t (*)(const uint64_t *,const uint64_t *),const uint64_t *,const uint64_t *);
int main(void) {
    uint64_t x=25,y=17;
    assert(public_ref_add(&x,&y)==42);
    assert(public_identity(&x,&x));
    retain_caller_address(&x);
    assert(read_retained()==25); x=26;
    assert(read_retained()==26);
    assert(call_unknown(public_ref_add,&x,&y)==43);
    clear_retained();
    puts("dynamic boundary: ref-add=42; identity=true; retained reads=25,26; indirect=43");
}
