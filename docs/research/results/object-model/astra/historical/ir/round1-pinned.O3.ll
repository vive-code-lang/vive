; ModuleID = 'round1_pinned_handles.8073771d0591250a-cgu.0'
source_filename = "round1_pinned_handles.8073771d0591250a-cgu.0"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@vtable.0 = private unnamed_addr constant <{ [24 x i8], ptr, ptr, ptr }> <{ [24 x i8] c"\00\00\00\00\00\00\00\00\08\00\00\00\00\00\00\00\08\00\00\00\00\00\00\00", ptr @"_ZN4core3ops8function6FnOnce40call_once$u7b$$u7b$vtable.shim$u7d$$u7d$17h26ddf63dcce2cd3bE", ptr @"_ZN3std2rt10lang_start28_$u7b$$u7b$closure$u7d$$u7d$17h309bb724c9cd1b17E", ptr @"_ZN3std2rt10lang_start28_$u7b$$u7b$closure$u7d$$u7d$17h309bb724c9cd1b17E" }>, align 8
@__rust_no_alloc_shim_is_unstable = external global i8
@alloc_94477af5ad96738c05d30de3134a11af = private unnamed_addr constant [85 x i8] c"$EXPERIMENT_ROOT/src/round1_pinned_handles.rs", align 1
@alloc_0f011e66980a3ecb361bc58593c8d25d = private unnamed_addr constant [8 x i8] c"+\00\00\00\00\00\00\00", align 8
@alloc_b3e0a771fc656197b08ac19efaee8fd8 = private unnamed_addr constant <{ ptr, [16 x i8] }> <{ ptr @alloc_94477af5ad96738c05d30de3134a11af, [16 x i8] c"U\00\00\00\00\00\00\00\14\00\00\00\05\00\00\00" }>, align 8
@alloc_eb260755a4fe1464fad4c2bfd89d9ad3 = private unnamed_addr constant [73 x i8] c"pinned pointee unchanged=true; private read=43; handle transfer accepted\0A", align 1
@alloc_6f10f3d5116788b0cc015bf01aac0834 = private unnamed_addr constant <{ ptr, [8 x i8] }> <{ ptr @alloc_eb260755a4fe1464fad4c2bfd89d9ad3, [8 x i8] c"I\00\00\00\00\00\00\00" }>, align 8

; std::rt::lang_start
; Function Attrs: nounwind nonlazybind
define hidden noundef i64 @_ZN3std2rt10lang_start17hf51cfa5ecc21b012E(ptr noundef nonnull %main, i64 noundef %argc, ptr noundef %argv, i8 noundef %sigpipe) unnamed_addr #0 {
start:
  %_7 = alloca [8 x i8], align 8
  call void @llvm.lifetime.start.p0(i64 8, ptr nonnull %_7)
  store ptr %main, ptr %_7, align 8
; call std::rt::lang_start_internal
  %_0 = call noundef i64 @_ZN3std2rt19lang_start_internal17h418648f91f5be3a1E(ptr noundef nonnull align 1 %_7, ptr noalias noundef nonnull readonly align 8 dereferenceable(48) @vtable.0, i64 noundef %argc, ptr noundef %argv, i8 noundef %sigpipe) #6
  call void @llvm.lifetime.end.p0(i64 8, ptr nonnull %_7)
  ret i64 %_0
}

; std::rt::lang_start::{{closure}}
; Function Attrs: inlinehint nounwind nonlazybind
define internal noundef i32 @"_ZN3std2rt10lang_start28_$u7b$$u7b$closure$u7d$$u7d$17h309bb724c9cd1b17E"(ptr noalias nocapture noundef readonly align 8 dereferenceable(8) %_1) unnamed_addr #1 {
start:
  %_4 = load ptr, ptr %_1, align 8, !nonnull !4, !noundef !4
; call std::sys::backtrace::__rust_begin_short_backtrace
  tail call fastcc void @_ZN3std3sys9backtrace28__rust_begin_short_backtrace17hc65182a7c89c408cE(ptr noundef nonnull %_4) #6
  ret i32 0
}

; std::sys::backtrace::__rust_begin_short_backtrace
; Function Attrs: noinline nounwind nonlazybind
define internal fastcc void @_ZN3std3sys9backtrace28__rust_begin_short_backtrace17hc65182a7c89c408cE(ptr nocapture noundef nonnull readonly %f) unnamed_addr #2 {
start:
  tail call void %f() #6
  tail call void asm sideeffect "", "~{memory}"() #6, !srcloc !5
  ret void
}

; core::ops::function::FnOnce::call_once{{vtable.shim}}
; Function Attrs: inlinehint nounwind nonlazybind
define internal noundef i32 @"_ZN4core3ops8function6FnOnce40call_once$u7b$$u7b$vtable.shim$u7d$$u7d$17h26ddf63dcce2cd3bE"(ptr nocapture noundef readonly %_1) unnamed_addr #1 {
start:
  %0 = load ptr, ptr %_1, align 8, !nonnull !4, !noundef !4
; call std::sys::backtrace::__rust_begin_short_backtrace
  tail call fastcc void @_ZN3std3sys9backtrace28__rust_begin_short_backtrace17hc65182a7c89c408cE(ptr noundef nonnull readonly %0) #6, !noalias !6
  ret i32 0
}

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind nonlazybind willreturn memory(none)
define dso_local noundef nonnull align 8 ptr @carry_pin(ptr noundef nonnull readnone returned align 8 %handle) unnamed_addr #3 {
start:
  ret ptr %handle
}

; round1_pinned_handles::main
; Function Attrs: nounwind nonlazybind
define internal void @_ZN21round1_pinned_handles4main17h9be65d56a4e7cb53E() unnamed_addr #0 personality ptr @rust_eh_personality {
start:
  %0 = alloca [8 x i8], align 8
  %_17 = alloca [48 x i8], align 8
  %_15 = alloca [48 x i8], align 8
  %value = alloca [8 x i8], align 8
  call void @llvm.lifetime.start.p0(i64 8, ptr nonnull %0)
  store i64 43, ptr %0, align 8
  call void asm sideeffect "", "r,~{memory}"(ptr nonnull %0) #6, !srcloc !5
  %_2 = load i64, ptr %0, align 8, !noundef !4
  call void @llvm.lifetime.end.p0(i64 8, ptr nonnull %0)
  %1 = load volatile i8, ptr @__rust_no_alloc_shim_is_unstable, align 1
  call void @llvm.lifetime.start.p0(i64 8, ptr nonnull %value)
  store i64 %_2, ptr %value, align 8
  %_11 = icmp eq i64 %_2, 43
  br i1 %_11, label %bb5, label %bb6, !prof !9

bb6:                                              ; preds = %start
  call void @llvm.lifetime.start.p0(i64 48, ptr nonnull %_15)
  store ptr null, ptr %_15, align 8
; call core::panicking::assert_failed
  call void @_ZN4core9panicking13assert_failed17h98690ac06c2fcb54E(i8 noundef 0, ptr noalias noundef nonnull readonly align 8 dereferenceable(8) %value, ptr noalias noundef nonnull readonly align 8 dereferenceable(8) @alloc_0f011e66980a3ecb361bc58593c8d25d, ptr noalias nocapture noundef nonnull align 8 dereferenceable(48) %_15, ptr noalias noundef nonnull readonly align 8 dereferenceable(24) @alloc_b3e0a771fc656197b08ac19efaee8fd8) #7
  unreachable

bb5:                                              ; preds = %start
  call void @llvm.lifetime.start.p0(i64 48, ptr nonnull %_17)
  store ptr @alloc_6f10f3d5116788b0cc015bf01aac0834, ptr %_17, align 8
  %2 = getelementptr inbounds nuw i8, ptr %_17, i64 8
  store i64 1, ptr %2, align 8
  %3 = getelementptr inbounds nuw i8, ptr %_17, i64 32
  store ptr null, ptr %3, align 8
  %4 = getelementptr inbounds nuw i8, ptr %_17, i64 16
  store ptr inttoptr (i64 8 to ptr), ptr %4, align 8
  %5 = getelementptr inbounds nuw i8, ptr %_17, i64 24
  store i64 0, ptr %5, align 8
; call std::io::stdio::_print
  call void @_ZN3std2io5stdio6_print17h83d703bcf3ee60d9E(ptr noalias nocapture noundef nonnull align 8 dereferenceable(48) %_17) #6
  call void @llvm.lifetime.end.p0(i64 48, ptr nonnull %_17)
  call void @llvm.lifetime.end.p0(i64 8, ptr nonnull %value)
  ret void
}

; std::rt::lang_start_internal
; Function Attrs: nounwind nonlazybind
declare noundef i64 @_ZN3std2rt19lang_start_internal17h418648f91f5be3a1E(ptr noundef nonnull align 1, ptr noalias noundef readonly align 8 dereferenceable(48), i64 noundef, ptr noundef, i8 noundef) unnamed_addr #0

; Function Attrs: nounwind nonlazybind
declare noundef range(i32 0, 10) i32 @rust_eh_personality(i32 noundef, i32 noundef, i64 noundef, ptr noundef, ptr noundef) unnamed_addr #0

; core::panicking::assert_failed
; Function Attrs: cold minsize noinline noreturn nounwind nonlazybind optsize
declare void @_ZN4core9panicking13assert_failed17h98690ac06c2fcb54E(i8 noundef range(i8 0, 3), ptr noalias noundef readonly align 8 dereferenceable(8), ptr noalias noundef readonly align 8 dereferenceable(8), ptr noalias nocapture noundef align 8 dereferenceable(48), ptr noalias noundef readonly align 8 dereferenceable(24)) unnamed_addr #4

; std::io::stdio::_print
; Function Attrs: nounwind nonlazybind
declare void @_ZN3std2io5stdio6_print17h83d703bcf3ee60d9E(ptr noalias nocapture noundef align 8 dereferenceable(48)) unnamed_addr #0

; Function Attrs: nounwind nonlazybind
define noundef i32 @main(i32 %0, ptr %1) unnamed_addr #0 {
top:
  %_7.i = alloca [8 x i8], align 8
  %2 = sext i32 %0 to i64
  call void @llvm.lifetime.start.p0(i64 8, ptr nonnull %_7.i)
  store ptr @_ZN21round1_pinned_handles4main17h9be65d56a4e7cb53E, ptr %_7.i, align 8
; call std::rt::lang_start_internal
  %_0.i = call noundef i64 @_ZN3std2rt19lang_start_internal17h418648f91f5be3a1E(ptr noundef nonnull align 1 %_7.i, ptr noalias noundef nonnull readonly align 8 dereferenceable(48) @vtable.0, i64 noundef %2, ptr noundef %1, i8 noundef 0) #6
  call void @llvm.lifetime.end.p0(i64 8, ptr nonnull %_7.i)
  %3 = trunc i64 %_0.i to i32
  ret i32 %3
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.start.p0(i64 immarg, ptr nocapture) #5

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.end.p0(i64 immarg, ptr nocapture) #5

attributes #0 = { nounwind nonlazybind "probe-stack"="inline-asm" "target-cpu"="x86-64" }
attributes #1 = { inlinehint nounwind nonlazybind "probe-stack"="inline-asm" "target-cpu"="x86-64" }
attributes #2 = { noinline nounwind nonlazybind "probe-stack"="inline-asm" "target-cpu"="x86-64" }
attributes #3 = { mustprogress nofree noinline norecurse nosync nounwind nonlazybind willreturn memory(none) "probe-stack"="inline-asm" "target-cpu"="x86-64" }
attributes #4 = { cold minsize noinline noreturn nounwind nonlazybind optsize "probe-stack"="inline-asm" "target-cpu"="x86-64" }
attributes #5 = { mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #6 = { nounwind }
attributes #7 = { noreturn nounwind }

!llvm.module.flags = !{!0, !1, !2}
!llvm.ident = !{!3}

!0 = !{i32 8, !"PIC Level", i32 2}
!1 = !{i32 7, !"PIE Level", i32 2}
!2 = !{i32 2, !"RtLibUseGOT", i32 1}
!3 = !{!"rustc version 1.87.0 (17067e9ac 2025-05-09)"}
!4 = !{}
!5 = !{i64 5613659696132469}
!6 = !{!7}
!7 = distinct !{!7, !8, !"_ZN3std2rt10lang_start28_$u7b$$u7b$closure$u7d$$u7d$17h309bb724c9cd1b17E: %_1"}
!8 = distinct !{!8, !"_ZN3std2rt10lang_start28_$u7b$$u7b$closure$u7d$$u7d$17h309bb724c9cd1b17E"}
!9 = !{!"branch_weights", !"expected", i32 2000, i32 1}
