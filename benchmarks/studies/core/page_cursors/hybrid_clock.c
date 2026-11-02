#define _GNU_SOURCE
#include <stdint.h>
#include <stdlib.h>
#include <stdio.h>
#include <stdbool.h>
#include <time.h>
bool __real_vive_mp3_hybrid_frame(const uint8_t *p0, size_t n0, const uint8_t *p1, size_t n1, const uint8_t *p2, size_t n2, const uint8_t *p3, size_t n3, const uint8_t *p4, size_t n4, const uint8_t *p5, size_t n5, const uint8_t *p6, size_t n6, const uint8_t *p7, size_t n7, const uint8_t *p8, size_t n8, uint8_t *p9, size_t n9, uint8_t *p10, size_t n10, uint8_t *p11, size_t n11, uint8_t *p12, size_t n12, uint8_t *p13, size_t n13, uint8_t *p14, size_t n14, uint8_t *p15, size_t n15, uint8_t *p16, size_t n16, uint8_t *p17, size_t n17, uint64_t x18, uint64_t *result);
static uint64_t total,calls;
static uint64_t now(void){struct timespec t;clock_gettime(CLOCK_MONOTONIC_RAW,&t);return (uint64_t)t.tv_sec*1000000000+t.tv_nsec;}
__attribute__((destructor)) static void report(void){fprintf(stderr,"HYBRID %lu %lu\n",calls,total);}
bool __wrap_vive_mp3_hybrid_frame(const uint8_t *p0, size_t n0, const uint8_t *p1, size_t n1, const uint8_t *p2, size_t n2, const uint8_t *p3, size_t n3, const uint8_t *p4, size_t n4, const uint8_t *p5, size_t n5, const uint8_t *p6, size_t n6, const uint8_t *p7, size_t n7, const uint8_t *p8, size_t n8, uint8_t *p9, size_t n9, uint8_t *p10, size_t n10, uint8_t *p11, size_t n11, uint8_t *p12, size_t n12, uint8_t *p13, size_t n13, uint8_t *p14, size_t n14, uint8_t *p15, size_t n15, uint8_t *p16, size_t n16, uint8_t *p17, size_t n17, uint64_t x18, uint64_t *result){uint64_t start=now();bool ok=__real_vive_mp3_hybrid_frame(p0,n0,p1,n1,p2,n2,p3,n3,p4,n4,p5,n5,p6,n6,p7,n7,p8,n8,p9,n9,p10,n10,p11,n11,p12,n12,p13,n13,p14,n14,p15,n15,p16,n16,p17,n17,x18,result);total+=now()-start;calls++;return ok;}
