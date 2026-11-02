#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
extern void *__libc_malloc(size_t);
static bool active;
static struct { void *site; size_t count; } sites[20];
void *malloc(size_t n) {
    void *p = __libc_malloc(n);
    if (active && p && n == 16) {
        void *site = __builtin_return_address(0);
        for (size_t i = 0; i < 20; ++i) {
            if (!sites[i].site || sites[i].site == site) {
                sites[i].site = site;
                ++sites[i].count;
                break;
            }
        }
    }
    return p;
}
void allocation_audit_begin(void) { active = true; }
void allocation_audit_end(void) {
    active = false;
    for (size_t i = 0; i < 20 && sites[i].site; ++i)
        fprintf(stderr,"%p %zu\n",sites[i].site,sites[i].count);
}
