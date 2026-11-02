#include <stdbool.h>
#include <inttypes.h>
#include <stdio.h>
static bool collecting,inside_directory;
static uint64_t leaf_shifts,directory_shifts,leaf_shift_calls,directory_shift_calls,leaf_compares,directory_compares,leaf_split_moves;
#include "observed.c"
int main(void) { uint64_t n,q,s,r,h; while(scanf("%"SCNu64" %"SCNu64" %"SCNu64" %"SCNu64,&n,&q,&s,&r)==4) { collecting=true; inside_directory=false; leaf_shifts=directory_shifts=leaf_shift_calls=directory_shift_calls=leaf_compares=directory_compares=leaf_split_moves=0; h=0; if (!vive_btree_work(n,q,s,r,&h)) return 2; printf("%"PRIu64 " %"PRIu64 " %"PRIu64 " %"PRIu64 " %"PRIu64 " %"PRIu64 " %"PRIu64 " %"PRIu64 "\n",h,leaf_shifts,directory_shifts,leaf_shift_calls,directory_shift_calls,leaf_compares,directory_compares,leaf_split_moves); } }
