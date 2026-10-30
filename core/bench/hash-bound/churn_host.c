#include <assert.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
static bool measuring;
static unsigned attempts;
static void *allocate(size_t n) { attempts+=measuring; return malloc(n); }
static void *allocate_zero(size_t n,size_t size) { attempts+=measuring; return calloc(n,size); }
static void *resize(void *p,size_t n) {attempts+=measuring; return realloc(p,n);}
#define VV_MALLOC allocate
#define VV_CALLOC allocate_zero
#define VV_REALLOC resize
#include "churn_unit.c"
bool policy_churn_marker(uint64_t phase) { measuring=phase==1;return true; }
int main(void) {
    uint64_t n,rounds,seed,h;
    while(scanf("%" SCNu64 " %" SCNu64 " %" SCNu64,&n,&rounds,&seed)==3) {
        attempts=0;measuring=false;assert(vive_churn(n,rounds,seed,&h) && !measuring);
        printf("%" PRIu64 " %u\n",h,attempts);
    }
}
