; ModuleID = 'semantics.74429f38c35fe929-cgu.0'
source_filename = "semantics.74429f38c35fe929-cgu.0"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@vtable.0 = private unnamed_addr constant <{ [24 x i8], ptr, ptr, ptr }> <{ [24 x i8] c"\00\00\00\00\00\00\00\00\08\00\00\00\00\00\00\00\08\00\00\00\00\00\00\00", ptr @"_ZN4core3ops8function6FnOnce40call_once$u7b$$u7b$vtable.shim$u7d$$u7d$17h96bdb2314bfad340E", ptr @"_ZN3std2rt10lang_start28_$u7b$$u7b$closure$u7d$$u7d$17h8e61aefbacf3da5dE", ptr @"_ZN3std2rt10lang_start28_$u7b$$u7b$closure$u7d$$u7d$17h8e61aefbacf3da5dE" }>, align 8
@vtable.1 = private unnamed_addr constant <{ [24 x i8], ptr }> <{ [24 x i8] c"\00\00\00\00\00\00\00\00\08\00\00\00\00\00\00\00\08\00\00\00\00\00\00\00", ptr @"_ZN42_$LT$$RF$T$u20$as$u20$core..fmt..Debug$GT$3fmt17h0cceb17721e1b8b3E" }>, align 8
@vtable.2 = private unnamed_addr constant <{ [24 x i8], ptr }> <{ [24 x i8] c"\00\00\00\00\00\00\00\00\08\00\00\00\00\00\00\00\08\00\00\00\00\00\00\00", ptr @"_ZN42_$LT$$RF$T$u20$as$u20$core..fmt..Debug$GT$3fmt17h5df543268d73e1c1E" }>, align 8
@vtable.3 = private unnamed_addr constant <{ [24 x i8], ptr }> <{ [24 x i8] c"\00\00\00\00\00\00\00\00\08\00\00\00\00\00\00\00\08\00\00\00\00\00\00\00", ptr @"_ZN42_$LT$$RF$T$u20$as$u20$core..fmt..Debug$GT$3fmt17he81be2f7493ebe2eE" }>, align 8
@vtable.4 = private unnamed_addr constant <{ [24 x i8], ptr }> <{ [24 x i8] c"\00\00\00\00\00\00\00\00\08\00\00\00\00\00\00\00\08\00\00\00\00\00\00\00", ptr @"_ZN42_$LT$$RF$T$u20$as$u20$core..fmt..Debug$GT$3fmt17hda78b3ec8b4bc79cE" }>, align 8
@_ZN9semantics6CLONES17h99f2dc80b43caac9E = internal global [8 x i8] zeroinitializer, align 8
@_ZN9semantics5DROPS17h7bc537bcc217a691E = internal global [8 x i8] zeroinitializer, align 8
@alloc_2b3632a8e47e171a30d6fbdd0cd871aa = private unnamed_addr constant [24 x i8] c"\11\00\00\00\00\00\00\00\11\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00", align 8
@alloc_0dc45344aff1aa89c8170550e9efd8e0 = private unnamed_addr constant [73 x i8] c"$EXPERIMENT_ROOT/src/semantics.rs", align 1
@alloc_f4d3299d60de2c1694779005aacbfd7b = private unnamed_addr constant <{ ptr, [16 x i8] }> <{ ptr @alloc_0dc45344aff1aa89c8170550e9efd8e0, [16 x i8] c"I\00\00\00\00\00\00\00/\00\00\00\05\00\00\00" }>, align 8
@alloc_863e45b052c6a7f62fd31d40e648196f = private unnamed_addr constant [48 x i8] c"Copy assignment calls Clone: 0; explicit Clone: ", align 1
@alloc_042e150f526346719474ffa35149c7ef = private unnamed_addr constant [21 x i8] c"; moved owner drops: ", align 1
@alloc_15ed398f5d9ba71865be7bc104a7d4c1 = private unnamed_addr constant [22 x i8] c" (forgotten owner: 0)\0A", align 1
@alloc_af44633b1e75aa44c12b225b80303e6b = private unnamed_addr constant <{ ptr, [8 x i8], ptr, [8 x i8], ptr, [8 x i8] }> <{ ptr @alloc_863e45b052c6a7f62fd31d40e648196f, [8 x i8] c"0\00\00\00\00\00\00\00", ptr @alloc_042e150f526346719474ffa35149c7ef, [8 x i8] c"\15\00\00\00\00\00\00\00", ptr @alloc_15ed398f5d9ba71865be7bc104a7d4c1, [8 x i8] c"\16\00\00\00\00\00\00\00" }>, align 8
@alloc_6ee7427036d713b9c142139feb2c80d1 = private unnamed_addr constant <{ ptr, [16 x i8] }> <{ ptr @alloc_0dc45344aff1aa89c8170550e9efd8e0, [16 x i8] c"I\00\00\00\00\00\00\008\00\00\00\05\00\00\00" }>, align 8
@alloc_12e29251e43da3c44e45378ae72a9564 = private unnamed_addr constant [129 x i8] c"borrowed identity=true; independent local-copy identity=false; local address-read=41; observer=41; returned borrow identity=true\0A", align 1
@alloc_cc894df4db84ccef2db0462826bdefe9 = private unnamed_addr constant <{ ptr, [8 x i8] }> <{ ptr @alloc_12e29251e43da3c44e45378ae72a9564, [8 x i8] c"\81\00\00\00\00\00\00\00" }>, align 8
@alloc_6ae9983d152905f8bf2fc485716c844e = private unnamed_addr constant [16 x i8] c"\07\00\00\00\00\00\00\00\08\00\00\00\00\00\00\00", align 8
@alloc_96922faf49d0d1fb45ee29a9d47433bf = private unnamed_addr constant <{ ptr, [16 x i8] }> <{ ptr @alloc_0dc45344aff1aa89c8170550e9efd8e0, [16 x i8] c"I\00\00\00\00\00\00\00=\00\00\00\09\00\00\00" }>, align 8
@alloc_0be8bbf8cf00e859d77de6a2b3c4272c = private unnamed_addr constant [40 x i8] c"shared Cell across synchronous callback=", align 1
@alloc_49a1e817e911805af64bbc7efb390101 = private unnamed_addr constant [1 x i8] c"\0A", align 1
@alloc_2bf956c9823d62a02135fffe759b4ad2 = private unnamed_addr constant <{ ptr, [8 x i8], ptr, [8 x i8] }> <{ ptr @alloc_0be8bbf8cf00e859d77de6a2b3c4272c, [8 x i8] c"(\00\00\00\00\00\00\00", ptr @alloc_49a1e817e911805af64bbc7efb390101, [8 x i8] c"\01\00\00\00\00\00\00\00" }>, align 8
@"_ZN9semantics4CELL29_$u7b$$u7b$constant$u7d$$u7d$28_$u7b$$u7b$closure$u7d$$u7d$3VAL17hd696ab6acad89924E.0" = internal thread_local unnamed_addr global i1 false, align 8

; std::rt::lang_start
; Function Attrs: nounwind nonlazybind
define hidden noundef i64 @_ZN3std2rt10lang_start17hd0b18d50d6d04f7dE(ptr noundef nonnull %main, i64 noundef %argc, ptr noundef %argv, i8 noundef %sigpipe) unnamed_addr #0 {
start:
  %_7 = alloca [8 x i8], align 8
  call void @llvm.lifetime.start.p0(i64 8, ptr nonnull %_7)
  store ptr %main, ptr %_7, align 8
; call std::rt::lang_start_internal
  %_0 = call noundef i64 @_ZN3std2rt19lang_start_internal17h418648f91f5be3a1E(ptr noundef nonnull align 1 %_7, ptr noalias noundef nonnull readonly align 8 dereferenceable(48) @vtable.0, i64 noundef %argc, ptr noundef %argv, i8 noundef %sigpipe) #8
  call void @llvm.lifetime.end.p0(i64 8, ptr nonnull %_7)
  ret i64 %_0
}

; std::rt::lang_start::{{closure}}
; Function Attrs: inlinehint nounwind nonlazybind
define internal noundef i32 @"_ZN3std2rt10lang_start28_$u7b$$u7b$closure$u7d$$u7d$17h8e61aefbacf3da5dE"(ptr noalias nocapture noundef readonly align 8 dereferenceable(8) %_1) unnamed_addr #1 {
start:
  %_4 = load ptr, ptr %_1, align 8, !nonnull !4, !noundef !4
; call std::sys::backtrace::__rust_begin_short_backtrace
  tail call fastcc void @_ZN3std3sys9backtrace28__rust_begin_short_backtrace17h38da345db86d1cd1E(ptr noundef nonnull %_4) #8
  ret i32 0
}

; std::sys::backtrace::__rust_begin_short_backtrace
; Function Attrs: noinline nounwind nonlazybind
define internal fastcc void @_ZN3std3sys9backtrace28__rust_begin_short_backtrace17h38da345db86d1cd1E(ptr nocapture noundef nonnull readonly %f) unnamed_addr #2 {
start:
  tail call void %f() #8
  tail call void asm sideeffect "", "~{memory}"() #8, !srcloc !5
  ret void
}

; <&T as core::fmt::Debug>::fmt
; Function Attrs: nounwind nonlazybind
define internal noundef zeroext i1 @"_ZN42_$LT$$RF$T$u20$as$u20$core..fmt..Debug$GT$3fmt17h0cceb17721e1b8b3E"(ptr noalias nocapture noundef readonly align 8 dereferenceable(8) %self, ptr noalias noundef align 8 dereferenceable(24) %f) unnamed_addr #0 {
start:
  %T.i = alloca [8 x i8], align 8
  %U.i = alloca [8 x i8], align 8
  %builder.i = alloca [24 x i8], align 8
  %_3 = load ptr, ptr %self, align 8, !nonnull !4, !align !6, !noundef !4
  call void @llvm.lifetime.start.p0(i64 24, ptr nonnull %builder.i), !noalias !7
; call core::fmt::Formatter::debug_tuple
  call void @_ZN4core3fmt9Formatter11debug_tuple17ha4d9e34ce973ef45E(ptr noalias nocapture noundef nonnull sret([24 x i8]) align 8 dereferenceable(24) %builder.i, ptr noalias noundef nonnull align 8 dereferenceable(24) %f, ptr noalias noundef nonnull readonly align 1 inttoptr (i64 1 to ptr), i64 noundef 0) #8, !noalias !11
  call void @llvm.lifetime.start.p0(i64 8, ptr nonnull %U.i), !noalias !7
  store ptr %_3, ptr %U.i, align 8, !noalias !7
  call void @llvm.lifetime.start.p0(i64 8, ptr nonnull %T.i), !noalias !7
  %0 = getelementptr inbounds nuw i8, ptr %_3, i64 8
  store ptr %0, ptr %T.i, align 8, !noalias !7
; call core::fmt::builders::DebugTuple::field
  %_6.i = call noundef align 8 dereferenceable(24) ptr @_ZN4core3fmt8builders10DebugTuple5field17h090e461c162ae9ffE(ptr noalias noundef nonnull align 8 dereferenceable(24) %builder.i, ptr noundef nonnull align 1 %U.i, ptr noalias noundef nonnull readonly align 8 dereferenceable(32) @vtable.3) #8
; call core::fmt::builders::DebugTuple::field
  %_10.i = call noundef align 8 dereferenceable(24) ptr @_ZN4core3fmt8builders10DebugTuple5field17h090e461c162ae9ffE(ptr noalias noundef nonnull align 8 dereferenceable(24) %builder.i, ptr noundef nonnull align 1 %T.i, ptr noalias noundef nonnull readonly align 8 dereferenceable(32) @vtable.3) #8
; call core::fmt::builders::DebugTuple::finish
  %_0.i = call noundef zeroext i1 @_ZN4core3fmt8builders10DebugTuple6finish17h84c7b5697523884aE(ptr noalias noundef nonnull align 8 dereferenceable(24) %builder.i) #8
  call void @llvm.lifetime.end.p0(i64 8, ptr nonnull %T.i), !noalias !7
  call void @llvm.lifetime.end.p0(i64 8, ptr nonnull %U.i), !noalias !7
  call void @llvm.lifetime.end.p0(i64 24, ptr nonnull %builder.i), !noalias !7
  ret i1 %_0.i
}

; <&T as core::fmt::Debug>::fmt
; Function Attrs: nounwind nonlazybind
define internal noundef zeroext i1 @"_ZN42_$LT$$RF$T$u20$as$u20$core..fmt..Debug$GT$3fmt17h5df543268d73e1c1E"(ptr noalias nocapture noundef readonly align 8 dereferenceable(8) %self, ptr noalias noundef align 8 dereferenceable(24) %f) unnamed_addr #0 {
start:
  %T.i = alloca [8 x i8], align 8
  %U.i = alloca [8 x i8], align 8
  %V.i = alloca [8 x i8], align 8
  %builder.i = alloca [24 x i8], align 8
  %_3 = load ptr, ptr %self, align 8, !nonnull !4, !align !6, !noundef !4
  call void @llvm.lifetime.start.p0(i64 24, ptr nonnull %builder.i), !noalias !12
; call core::fmt::Formatter::debug_tuple
  call void @_ZN4core3fmt9Formatter11debug_tuple17ha4d9e34ce973ef45E(ptr noalias nocapture noundef nonnull sret([24 x i8]) align 8 dereferenceable(24) %builder.i, ptr noalias noundef nonnull align 8 dereferenceable(24) %f, ptr noalias noundef nonnull readonly align 1 inttoptr (i64 1 to ptr), i64 noundef 0) #8, !noalias !16
  call void @llvm.lifetime.start.p0(i64 8, ptr nonnull %V.i), !noalias !12
  store ptr %_3, ptr %V.i, align 8, !noalias !12
  call void @llvm.lifetime.start.p0(i64 8, ptr nonnull %U.i), !noalias !12
  %0 = getelementptr inbounds nuw i8, ptr %_3, i64 8
  store ptr %0, ptr %U.i, align 8, !noalias !12
  call void @llvm.lifetime.start.p0(i64 8, ptr nonnull %T.i), !noalias !12
  %1 = getelementptr inbounds nuw i8, ptr %_3, i64 16
  store ptr %1, ptr %T.i, align 8, !noalias !12
; call core::fmt::builders::DebugTuple::field
  %_7.i = call noundef align 8 dereferenceable(24) ptr @_ZN4core3fmt8builders10DebugTuple5field17h090e461c162ae9ffE(ptr noalias noundef nonnull align 8 dereferenceable(24) %builder.i, ptr noundef nonnull align 1 %V.i, ptr noalias noundef nonnull readonly align 8 dereferenceable(32) @vtable.3) #8
; call core::fmt::builders::DebugTuple::field
  %_11.i = call noundef align 8 dereferenceable(24) ptr @_ZN4core3fmt8builders10DebugTuple5field17h090e461c162ae9ffE(ptr noalias noundef nonnull align 8 dereferenceable(24) %builder.i, ptr noundef nonnull align 1 %U.i, ptr noalias noundef nonnull readonly align 8 dereferenceable(32) @vtable.3) #8
; call core::fmt::builders::DebugTuple::field
  %_15.i = call noundef align 8 dereferenceable(24) ptr @_ZN4core3fmt8builders10DebugTuple5field17h090e461c162ae9ffE(ptr noalias noundef nonnull align 8 dereferenceable(24) %builder.i, ptr noundef nonnull align 1 %T.i, ptr noalias noundef nonnull readonly align 8 dereferenceable(32) @vtable.4) #8
; call core::fmt::builders::DebugTuple::finish
  %_0.i = call noundef zeroext i1 @_ZN4core3fmt8builders10DebugTuple6finish17h84c7b5697523884aE(ptr noalias noundef nonnull align 8 dereferenceable(24) %builder.i) #8
  call void @llvm.lifetime.end.p0(i64 8, ptr nonnull %T.i), !noalias !12
  call void @llvm.lifetime.end.p0(i64 8, ptr nonnull %U.i), !noalias !12
  call void @llvm.lifetime.end.p0(i64 8, ptr nonnull %V.i), !noalias !12
  call void @llvm.lifetime.end.p0(i64 24, ptr nonnull %builder.i), !noalias !12
  ret i1 %_0.i
}

; <&T as core::fmt::Debug>::fmt
; Function Attrs: nounwind nonlazybind
define internal noundef zeroext i1 @"_ZN42_$LT$$RF$T$u20$as$u20$core..fmt..Debug$GT$3fmt17hda78b3ec8b4bc79cE"(ptr noalias nocapture noundef readonly align 8 dereferenceable(8) %self, ptr noalias noundef align 8 dereferenceable(24) %f) unnamed_addr #0 {
start:
  %_3 = load ptr, ptr %self, align 8, !nonnull !4, !align !6, !noundef !4
  %0 = getelementptr inbounds nuw i8, ptr %f, i64 16
  %_4.i = load i32, ptr %0, align 8, !alias.scope !17, !noalias !20, !noundef !4
  %_3.i = and i32 %_4.i, 33554432
  %1 = icmp eq i32 %_3.i, 0
  br i1 %1, label %bb2.i, label %bb1.i

bb2.i:                                            ; preds = %start
  %_5.i = and i32 %_4.i, 67108864
  %2 = icmp eq i32 %_5.i, 0
  br i1 %2, label %bb4.i, label %bb3.i

bb1.i:                                            ; preds = %start
; call core::fmt::num::<impl core::fmt::LowerHex for usize>::fmt
  %3 = tail call noundef zeroext i1 @"_ZN4core3fmt3num55_$LT$impl$u20$core..fmt..LowerHex$u20$for$u20$usize$GT$3fmt17hc08374d1f02bcbbeE"(ptr noalias noundef nonnull readonly align 8 dereferenceable(8) %_3, ptr noalias noundef nonnull align 8 dereferenceable(24) %f) #8
  br label %"_ZN4core3fmt3num52_$LT$impl$u20$core..fmt..Debug$u20$for$u20$usize$GT$3fmt17h0cbf09c9eaa03d71E.exit"

bb4.i:                                            ; preds = %bb2.i
; call core::fmt::num::imp::<impl core::fmt::Display for usize>::fmt
  %4 = tail call noundef zeroext i1 @"_ZN4core3fmt3num3imp54_$LT$impl$u20$core..fmt..Display$u20$for$u20$usize$GT$3fmt17h9a4f8e29c7e526f3E"(ptr noalias noundef nonnull readonly align 8 dereferenceable(8) %_3, ptr noalias noundef nonnull align 8 dereferenceable(24) %f) #8
  br label %"_ZN4core3fmt3num52_$LT$impl$u20$core..fmt..Debug$u20$for$u20$usize$GT$3fmt17h0cbf09c9eaa03d71E.exit"

bb3.i:                                            ; preds = %bb2.i
; call core::fmt::num::<impl core::fmt::UpperHex for usize>::fmt
  %5 = tail call noundef zeroext i1 @"_ZN4core3fmt3num55_$LT$impl$u20$core..fmt..UpperHex$u20$for$u20$usize$GT$3fmt17hde877d4dd6252471E"(ptr noalias noundef nonnull readonly align 8 dereferenceable(8) %_3, ptr noalias noundef nonnull align 8 dereferenceable(24) %f) #8
  br label %"_ZN4core3fmt3num52_$LT$impl$u20$core..fmt..Debug$u20$for$u20$usize$GT$3fmt17h0cbf09c9eaa03d71E.exit"

"_ZN4core3fmt3num52_$LT$impl$u20$core..fmt..Debug$u20$for$u20$usize$GT$3fmt17h0cbf09c9eaa03d71E.exit": ; preds = %bb1.i, %bb4.i, %bb3.i
  %_0.sroa.0.0.in.i = phi i1 [ %4, %bb4.i ], [ %5, %bb3.i ], [ %3, %bb1.i ]
  ret i1 %_0.sroa.0.0.in.i
}

; <&T as core::fmt::Debug>::fmt
; Function Attrs: nounwind nonlazybind
define internal noundef zeroext i1 @"_ZN42_$LT$$RF$T$u20$as$u20$core..fmt..Debug$GT$3fmt17he81be2f7493ebe2eE"(ptr noalias nocapture noundef readonly align 8 dereferenceable(8) %self, ptr noalias noundef align 8 dereferenceable(24) %f) unnamed_addr #0 {
start:
  %_3 = load ptr, ptr %self, align 8, !nonnull !4, !align !6, !noundef !4
  %0 = getelementptr inbounds nuw i8, ptr %f, i64 16
  %_4.i = load i32, ptr %0, align 8, !alias.scope !22, !noalias !25, !noundef !4
  %_3.i = and i32 %_4.i, 33554432
  %1 = icmp eq i32 %_3.i, 0
  br i1 %1, label %bb2.i, label %bb1.i

bb2.i:                                            ; preds = %start
  %_5.i = and i32 %_4.i, 67108864
  %2 = icmp eq i32 %_5.i, 0
  br i1 %2, label %bb4.i, label %bb3.i

bb1.i:                                            ; preds = %start
; call core::fmt::num::<impl core::fmt::LowerHex for u64>::fmt
  %3 = tail call noundef zeroext i1 @"_ZN4core3fmt3num53_$LT$impl$u20$core..fmt..LowerHex$u20$for$u20$u64$GT$3fmt17h5cbaba46b1779ae8E"(ptr noalias noundef nonnull readonly align 8 dereferenceable(8) %_3, ptr noalias noundef nonnull align 8 dereferenceable(24) %f) #8
  br label %"_ZN4core3fmt3num50_$LT$impl$u20$core..fmt..Debug$u20$for$u20$u64$GT$3fmt17h14165b755f66f960E.exit"

bb4.i:                                            ; preds = %bb2.i
; call core::fmt::num::imp::<impl core::fmt::Display for u64>::fmt
  %4 = tail call noundef zeroext i1 @"_ZN4core3fmt3num3imp52_$LT$impl$u20$core..fmt..Display$u20$for$u20$u64$GT$3fmt17hb51ab9b48ea05d8aE"(ptr noalias noundef nonnull readonly align 8 dereferenceable(8) %_3, ptr noalias noundef nonnull align 8 dereferenceable(24) %f) #8
  br label %"_ZN4core3fmt3num50_$LT$impl$u20$core..fmt..Debug$u20$for$u20$u64$GT$3fmt17h14165b755f66f960E.exit"

bb3.i:                                            ; preds = %bb2.i
; call core::fmt::num::<impl core::fmt::UpperHex for u64>::fmt
  %5 = tail call noundef zeroext i1 @"_ZN4core3fmt3num53_$LT$impl$u20$core..fmt..UpperHex$u20$for$u20$u64$GT$3fmt17h3365c8bfc3ad139aE"(ptr noalias noundef nonnull readonly align 8 dereferenceable(8) %_3, ptr noalias noundef nonnull align 8 dereferenceable(24) %f) #8
  br label %"_ZN4core3fmt3num50_$LT$impl$u20$core..fmt..Debug$u20$for$u20$u64$GT$3fmt17h14165b755f66f960E.exit"

"_ZN4core3fmt3num50_$LT$impl$u20$core..fmt..Debug$u20$for$u20$u64$GT$3fmt17h14165b755f66f960E.exit": ; preds = %bb1.i, %bb4.i, %bb3.i
  %_0.sroa.0.0.in.i = phi i1 [ %4, %bb4.i ], [ %5, %bb3.i ], [ %3, %bb1.i ]
  ret i1 %_0.sroa.0.0.in.i
}

; core::ops::function::FnOnce::call_once{{vtable.shim}}
; Function Attrs: inlinehint nounwind nonlazybind
define internal noundef i32 @"_ZN4core3ops8function6FnOnce40call_once$u7b$$u7b$vtable.shim$u7d$$u7d$17h96bdb2314bfad340E"(ptr nocapture noundef readonly %_1) unnamed_addr #1 {
start:
  %0 = load ptr, ptr %_1, align 8, !nonnull !4, !noundef !4
; call std::sys::backtrace::__rust_begin_short_backtrace
  tail call fastcc void @_ZN3std3sys9backtrace28__rust_begin_short_backtrace17h38da345db86d1cd1E(ptr noundef nonnull readonly %0) #8, !noalias !27
  ret i32 0
}

; core::panicking::assert_failed
; Function Attrs: cold minsize noinline noreturn nounwind nonlazybind optsize
define internal fastcc void @_ZN4core9panicking13assert_failed17h3cab371d3908131dE(ptr noalias noundef nonnull readonly align 8 dereferenceable(16) %0, ptr noalias nocapture noundef nonnull readonly align 8 dereferenceable(48) %args) unnamed_addr #3 {
start:
  %right = alloca [8 x i8], align 8
  %left = alloca [8 x i8], align 8
  store ptr %0, ptr %left, align 8
  store ptr @alloc_6ae9983d152905f8bf2fc485716c844e, ptr %right, align 8
; call core::panicking::assert_failed_inner
  call void @_ZN4core9panicking19assert_failed_inner17h8ef21d0b7efb59abE(i8 noundef 0, ptr noundef nonnull align 1 %left, ptr noalias noundef nonnull readonly align 8 dereferenceable(32) @vtable.1, ptr noundef nonnull align 1 %right, ptr noalias noundef nonnull readonly align 8 dereferenceable(32) @vtable.1, ptr noalias nocapture noundef nonnull readonly align 8 dereferenceable(48) %args, ptr noalias noundef nonnull readonly align 8 dereferenceable(24) @alloc_96922faf49d0d1fb45ee29a9d47433bf) #9
  unreachable
}

; core::panicking::assert_failed
; Function Attrs: cold minsize noinline noreturn nounwind nonlazybind optsize
define internal fastcc void @_ZN4core9panicking13assert_failed17h7e0973dbf7e37ec2E(ptr noalias noundef nonnull readonly align 8 dereferenceable(24) %0, ptr noalias nocapture noundef nonnull readonly align 8 dereferenceable(48) %args) unnamed_addr #3 {
start:
  %right = alloca [8 x i8], align 8
  %left = alloca [8 x i8], align 8
  store ptr %0, ptr %left, align 8
  store ptr @alloc_2b3632a8e47e171a30d6fbdd0cd871aa, ptr %right, align 8
; call core::panicking::assert_failed_inner
  call void @_ZN4core9panicking19assert_failed_inner17h8ef21d0b7efb59abE(i8 noundef 0, ptr noundef nonnull align 1 %left, ptr noalias noundef nonnull readonly align 8 dereferenceable(32) @vtable.2, ptr noundef nonnull align 1 %right, ptr noalias noundef nonnull readonly align 8 dereferenceable(32) @vtable.2, ptr noalias nocapture noundef nonnull readonly align 8 dereferenceable(48) %args, ptr noalias noundef nonnull readonly align 8 dereferenceable(24) @alloc_f4d3299d60de2c1694779005aacbfd7b) #9
  unreachable
}

; <(U,T) as core::fmt::Debug>::fmt
; Function Attrs: nounwind nonlazybind
define internal noundef zeroext i1 @"_ZN50_$LT$$LP$U$C$T$RP$$u20$as$u20$core..fmt..Debug$GT$3fmt17h447d8a62b6b5ced6E"(ptr noalias noundef readonly align 8 dereferenceable(16) %self, ptr noalias noundef align 8 dereferenceable(24) %f) unnamed_addr #0 {
start:
  %T = alloca [8 x i8], align 8
  %U = alloca [8 x i8], align 8
  %builder = alloca [24 x i8], align 8
  call void @llvm.lifetime.start.p0(i64 24, ptr nonnull %builder)
; call core::fmt::Formatter::debug_tuple
  call void @_ZN4core3fmt9Formatter11debug_tuple17ha4d9e34ce973ef45E(ptr noalias nocapture noundef nonnull sret([24 x i8]) align 8 dereferenceable(24) %builder, ptr noalias noundef nonnull align 8 dereferenceable(24) %f, ptr noalias noundef nonnull readonly align 1 inttoptr (i64 1 to ptr), i64 noundef 0) #8
  call void @llvm.lifetime.start.p0(i64 8, ptr nonnull %U)
  store ptr %self, ptr %U, align 8
  call void @llvm.lifetime.start.p0(i64 8, ptr nonnull %T)
  %0 = getelementptr inbounds nuw i8, ptr %self, i64 8
  store ptr %0, ptr %T, align 8
; call core::fmt::builders::DebugTuple::field
  %_6 = call noundef align 8 dereferenceable(24) ptr @_ZN4core3fmt8builders10DebugTuple5field17h090e461c162ae9ffE(ptr noalias noundef nonnull align 8 dereferenceable(24) %builder, ptr noundef nonnull align 1 %U, ptr noalias noundef nonnull readonly align 8 dereferenceable(32) @vtable.3) #8
; call core::fmt::builders::DebugTuple::field
  %_10 = call noundef align 8 dereferenceable(24) ptr @_ZN4core3fmt8builders10DebugTuple5field17h090e461c162ae9ffE(ptr noalias noundef nonnull align 8 dereferenceable(24) %builder, ptr noundef nonnull align 1 %T, ptr noalias noundef nonnull readonly align 8 dereferenceable(32) @vtable.3) #8
; call core::fmt::builders::DebugTuple::finish
  %_0 = call noundef zeroext i1 @_ZN4core3fmt8builders10DebugTuple6finish17h84c7b5697523884aE(ptr noalias noundef nonnull align 8 dereferenceable(24) %builder) #8
  call void @llvm.lifetime.end.p0(i64 8, ptr nonnull %T)
  call void @llvm.lifetime.end.p0(i64 8, ptr nonnull %U)
  call void @llvm.lifetime.end.p0(i64 24, ptr nonnull %builder)
  ret i1 %_0
}

; semantics::consume
; Function Attrs: mustprogress nofree noinline norecurse nounwind nonlazybind willreturn memory(readwrite, argmem: none, inaccessiblemem: none)
define internal fastcc void @_ZN9semantics7consume17h9f11561d55ce35a9E() unnamed_addr #4 {
start:
  %0 = atomicrmw add ptr @_ZN9semantics5DROPS17h7bc537bcc217a691E, i64 1 monotonic, align 8
  ret void
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind nonlazybind willreturn memory(none)
define dso_local noundef i64 @add_value(i64 noundef %a, i64 noundef %b) unnamed_addr #5 {
start:
  %_0 = add i64 %b, %a
  ret i64 %_0
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind nonlazybind willreturn memory(argmem: read)
define dso_local noundef i64 @add_borrow(ptr noalias nocapture noundef readonly align 8 dereferenceable(8) %a, ptr noalias nocapture noundef readonly align 8 dereferenceable(8) %b) unnamed_addr #6 {
start:
  %_3 = load i64, ptr %a, align 8, !noundef !4
  %_4 = load i64, ptr %b, align 8, !noundef !4
  %_0 = add i64 %_4, %_3
  ret i64 %_0
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind nonlazybind willreturn memory(none)
define dso_local noundef zeroext i1 @compare_borrow(ptr noalias noundef readonly align 8 dereferenceable(8) %a, ptr noundef readnone %expected) unnamed_addr #5 {
start:
  %_0 = icmp eq ptr %a, %expected
  ret i1 %_0
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind nonlazybind willreturn memory(none)
define dso_local noundef zeroext i1 @compare_local_copy(i64 noundef %0, ptr nocapture noundef readnone %expected) unnamed_addr #5 {
start:
  ret i1 false
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind nonlazybind willreturn memory(none)
define dso_local noundef i64 @address_then_read(i64 noundef returned %0) unnamed_addr #5 {
start:
  ret i64 %0
}

; Function Attrs: nounwind nonlazybind
define dso_local noundef i64 @address_to_observer(i64 noundef %0) unnamed_addr #0 {
start:
  %a = alloca [8 x i8], align 8
  store i64 %0, ptr %a, align 8
  %_0 = call noundef i64 @synchronous_observer(ptr noundef nonnull %a) #8
  ret i64 %_0
}

; Function Attrs: nounwind nonlazybind
define dso_local { i64, i64 } @read_through_callback(ptr nocapture noundef nonnull readonly align 8 %a, ptr nocapture noundef nonnull readonly %callback) unnamed_addr #0 {
start:
  %before = load i64, ptr %a, align 8, !noundef !4
  tail call void %callback() #8
  %_5 = load i64, ptr %a, align 8, !noundef !4
  %0 = insertvalue { i64, i64 } poison, i64 %before, 0
  %1 = insertvalue { i64, i64 } %0, i64 %_5, 1
  ret { i64, i64 } %1
}

; semantics::main
; Function Attrs: nounwind nonlazybind
define internal void @_ZN9semantics4main17h4cf159ac4b70e563E() unnamed_addr #0 personality ptr @rust_eh_personality {
"_ZN4core5tuple68_$LT$impl$u20$core..cmp..PartialEq$u20$for$u20$$LP$V$C$U$C$T$RP$$GT$2eq17h760479a0355772a9E.exit":
  %_12.i.i.i = alloca [16 x i8], align 8
  %_10.i.i.i = alloca [48 x i8], align 8
  %_8.i.i.i = alloca [48 x i8], align 8
  %result.i.i.i = alloca [16 x i8], align 8
  %a.i = alloca [8 x i8], align 8
  %_65 = alloca [48 x i8], align 8
  %_59 = alloca [48 x i8], align 8
  %_52 = alloca [8 x i8], align 8
  %n = alloca [8 x i8], align 8
  %_31 = alloca [8 x i8], align 8
  %_29 = alloca [8 x i8], align 8
  %_27 = alloca [32 x i8], align 8
  %_25 = alloca [48 x i8], align 8
  %_8 = alloca [48 x i8], align 8
  %_3 = alloca [24 x i8], align 8
  call void @llvm.lifetime.start.p0(i64 24, ptr nonnull %_3)
  %0 = load atomic i64, ptr @_ZN9semantics6CLONES17h99f2dc80b43caac9E monotonic, align 8
  store i64 17, ptr %_3, align 8
  %1 = getelementptr inbounds nuw i8, ptr %_3, i64 8
  store i64 17, ptr %1, align 8
  %2 = getelementptr inbounds nuw i8, ptr %_3, i64 16
  store i64 %0, ptr %2, align 8
  %_0.i2.i = icmp eq i64 %0, 0
  br i1 %_0.i2.i, label %bb18, label %bb3, !prof !30

bb3:                                              ; preds = %"_ZN4core5tuple68_$LT$impl$u20$core..cmp..PartialEq$u20$for$u20$$LP$V$C$U$C$T$RP$$GT$2eq17h760479a0355772a9E.exit"
  call void @llvm.lifetime.start.p0(i64 48, ptr nonnull %_8)
  store ptr null, ptr %_8, align 8
; call core::panicking::assert_failed
  call fastcc void @_ZN4core9panicking13assert_failed17h7e0973dbf7e37ec2E(ptr noalias noundef readonly align 8 dereferenceable(24) %_3, ptr noalias nocapture noundef align 8 dereferenceable(48) %_8) #9
  unreachable

bb18:                                             ; preds = %"_ZN4core5tuple68_$LT$impl$u20$core..cmp..PartialEq$u20$for$u20$$LP$V$C$U$C$T$RP$$GT$2eq17h760479a0355772a9E.exit"
  call void @llvm.lifetime.end.p0(i64 24, ptr nonnull %_3)
  %3 = atomicrmw add ptr @_ZN9semantics6CLONES17h99f2dc80b43caac9E, i64 1 monotonic, align 8
; call semantics::consume
  tail call fastcc void @_ZN9semantics7consume17h9f11561d55ce35a9E() #8
  call void @llvm.lifetime.start.p0(i64 48, ptr nonnull %_25)
  call void @llvm.lifetime.start.p0(i64 32, ptr nonnull %_27)
  call void @llvm.lifetime.start.p0(i64 8, ptr nonnull %_29)
  %4 = load atomic i64, ptr @_ZN9semantics6CLONES17h99f2dc80b43caac9E monotonic, align 8
  store i64 %4, ptr %_29, align 8
  call void @llvm.lifetime.start.p0(i64 8, ptr nonnull %_31)
  %5 = load atomic i64, ptr @_ZN9semantics5DROPS17h7bc537bcc217a691E monotonic, align 8
  store i64 %5, ptr %_31, align 8
  store ptr %_29, ptr %_27, align 8
  %_28.sroa.4.0..sroa_idx = getelementptr inbounds nuw i8, ptr %_27, i64 8
  store ptr @"_ZN4core3fmt3num3imp54_$LT$impl$u20$core..fmt..Display$u20$for$u20$usize$GT$3fmt17h9a4f8e29c7e526f3E", ptr %_28.sroa.4.0..sroa_idx, align 8
  %6 = getelementptr inbounds nuw i8, ptr %_27, i64 16
  store ptr %_31, ptr %6, align 8
  %_30.sroa.4.0..sroa_idx = getelementptr inbounds nuw i8, ptr %_27, i64 24
  store ptr @"_ZN4core3fmt3num3imp54_$LT$impl$u20$core..fmt..Display$u20$for$u20$usize$GT$3fmt17h9a4f8e29c7e526f3E", ptr %_30.sroa.4.0..sroa_idx, align 8
  store ptr @alloc_af44633b1e75aa44c12b225b80303e6b, ptr %_25, align 8
  %7 = getelementptr inbounds nuw i8, ptr %_25, i64 8
  store i64 3, ptr %7, align 8
  %8 = getelementptr inbounds nuw i8, ptr %_25, i64 32
  store ptr null, ptr %8, align 8
  %9 = getelementptr inbounds nuw i8, ptr %_25, i64 16
  store ptr %_27, ptr %9, align 8
  %10 = getelementptr inbounds nuw i8, ptr %_25, i64 24
  store i64 2, ptr %10, align 8
; call std::io::stdio::_print
  call void @_ZN3std2io5stdio6_print17h83d703bcf3ee60d9E(ptr noalias nocapture noundef nonnull align 8 dereferenceable(48) %_25) #8
  call void @llvm.lifetime.end.p0(i64 48, ptr nonnull %_25)
  call void @llvm.lifetime.end.p0(i64 8, ptr nonnull %_31)
  call void @llvm.lifetime.end.p0(i64 8, ptr nonnull %_29)
  call void @llvm.lifetime.end.p0(i64 32, ptr nonnull %_27)
  call void @llvm.lifetime.start.p0(i64 8, ptr nonnull %n)
  store i64 41, ptr %n, align 8
  call void asm sideeffect "", "r,~{memory}"(ptr nonnull %n) #8, !srcloc !5
  %_44 = load i64, ptr %n, align 8, !noundef !4
  call void @llvm.lifetime.start.p0(i64 8, ptr nonnull %_52)
  call void @llvm.lifetime.start.p0(i64 8, ptr nonnull %a.i)
  store i64 %_44, ptr %a.i, align 8
  %_0.i = call noundef i64 @synchronous_observer(ptr noundef nonnull %a.i) #8
  call void @llvm.lifetime.end.p0(i64 8, ptr nonnull %a.i)
  store i64 %_0.i, ptr %_52, align 8
  %_57 = load i64, ptr %n, align 8, !noundef !4
  %_55 = icmp eq i64 %_0.i, %_57
  br i1 %_55, label %bb21, label %bb22, !prof !30

bb22:                                             ; preds = %bb18
  call void @llvm.lifetime.start.p0(i64 48, ptr nonnull %_59)
  store ptr null, ptr %_59, align 8
; call core::panicking::assert_failed
  call void @_ZN4core9panicking13assert_failed17h98690ac06c2fcb54E(i8 noundef 0, ptr noalias noundef nonnull readonly align 8 dereferenceable(8) %_52, ptr noalias noundef nonnull readonly align 8 dereferenceable(8) %n, ptr noalias nocapture noundef nonnull align 8 dereferenceable(48) %_59, ptr noalias noundef nonnull readonly align 8 dereferenceable(24) @alloc_6ee7427036d713b9c142139feb2c80d1) #9
  unreachable

bb21:                                             ; preds = %bb18
  call void @llvm.lifetime.end.p0(i64 8, ptr nonnull %_52)
  call void @llvm.lifetime.start.p0(i64 48, ptr nonnull %_65)
  store ptr @alloc_cc894df4db84ccef2db0462826bdefe9, ptr %_65, align 8
  %11 = getelementptr inbounds nuw i8, ptr %_65, i64 8
  store i64 1, ptr %11, align 8
  %12 = getelementptr inbounds nuw i8, ptr %_65, i64 32
  store ptr null, ptr %12, align 8
  %13 = getelementptr inbounds nuw i8, ptr %_65, i64 16
  store ptr inttoptr (i64 8 to ptr), ptr %13, align 8
  %14 = getelementptr inbounds nuw i8, ptr %_65, i64 24
  store i64 0, ptr %14, align 8
; call std::io::stdio::_print
  call void @_ZN3std2io5stdio6_print17h83d703bcf3ee60d9E(ptr noalias nocapture noundef nonnull align 8 dereferenceable(48) %_65) #8
  call void @llvm.lifetime.end.p0(i64 48, ptr nonnull %_65)
  call void @llvm.lifetime.start.p0(i64 16, ptr nonnull %result.i.i.i)
  %before.i.i.i.i.b = load i1, ptr @"_ZN9semantics4CELL29_$u7b$$u7b$constant$u7d$$u7d$28_$u7b$$u7b$closure$u7d$$u7d$3VAL17hd696ab6acad89924E.0", align 8
  %before.i.i.i.i = select i1 %before.i.i.i.i.b, i64 8, i64 7
  store i1 true, ptr @"_ZN9semantics4CELL29_$u7b$$u7b$constant$u7d$$u7d$28_$u7b$$u7b$closure$u7d$$u7d$3VAL17hd696ab6acad89924E.0", align 8
  store i64 %before.i.i.i.i, ptr %result.i.i.i, align 8
  %15 = getelementptr inbounds nuw i8, ptr %result.i.i.i, i64 8
  store i64 8, ptr %15, align 8
  br i1 %before.i.i.i.i.b, label %bb3.i.i.i, label %"_ZN3std6thread5local17LocalKey$LT$T$GT$4with17hbd46d68ff17bdf51E.exit", !prof !31

bb3.i.i.i:                                        ; preds = %bb21
  call void @llvm.lifetime.start.p0(i64 48, ptr nonnull %_8.i.i.i)
  store ptr null, ptr %_8.i.i.i, align 8
; call core::panicking::assert_failed
  call fastcc void @_ZN4core9panicking13assert_failed17h3cab371d3908131dE(ptr noalias noundef readonly align 8 dereferenceable(16) %result.i.i.i, ptr noalias nocapture noundef align 8 dereferenceable(48) %_8.i.i.i) #9
  unreachable

"_ZN3std6thread5local17LocalKey$LT$T$GT$4with17hbd46d68ff17bdf51E.exit": ; preds = %bb21
  call void @llvm.lifetime.start.p0(i64 48, ptr nonnull %_10.i.i.i)
  call void @llvm.lifetime.start.p0(i64 16, ptr nonnull %_12.i.i.i)
  store ptr %result.i.i.i, ptr %_12.i.i.i, align 8
  %_13.sroa.4.0..sroa_idx.i.i.i = getelementptr inbounds nuw i8, ptr %_12.i.i.i, i64 8
  store ptr @"_ZN50_$LT$$LP$U$C$T$RP$$u20$as$u20$core..fmt..Debug$GT$3fmt17h447d8a62b6b5ced6E", ptr %_13.sroa.4.0..sroa_idx.i.i.i, align 8
  store ptr @alloc_2bf956c9823d62a02135fffe759b4ad2, ptr %_10.i.i.i, align 8
  %16 = getelementptr inbounds nuw i8, ptr %_10.i.i.i, i64 8
  store i64 2, ptr %16, align 8
  %17 = getelementptr inbounds nuw i8, ptr %_10.i.i.i, i64 32
  store ptr null, ptr %17, align 8
  %18 = getelementptr inbounds nuw i8, ptr %_10.i.i.i, i64 16
  store ptr %_12.i.i.i, ptr %18, align 8
  %19 = getelementptr inbounds nuw i8, ptr %_10.i.i.i, i64 24
  store i64 1, ptr %19, align 8
; call std::io::stdio::_print
  call void @_ZN3std2io5stdio6_print17h83d703bcf3ee60d9E(ptr noalias nocapture noundef nonnull align 8 dereferenceable(48) %_10.i.i.i) #8
  call void @llvm.lifetime.end.p0(i64 48, ptr nonnull %_10.i.i.i)
  call void @llvm.lifetime.end.p0(i64 16, ptr nonnull %_12.i.i.i)
  call void @llvm.lifetime.end.p0(i64 16, ptr nonnull %result.i.i.i)
  call void @llvm.lifetime.end.p0(i64 8, ptr nonnull %n)
  ret void
}

; std::rt::lang_start_internal
; Function Attrs: nounwind nonlazybind
declare noundef i64 @_ZN3std2rt19lang_start_internal17h418648f91f5be3a1E(ptr noundef nonnull align 1, ptr noalias noundef readonly align 8 dereferenceable(48), i64 noundef, ptr noundef, i8 noundef) unnamed_addr #0

; Function Attrs: nounwind nonlazybind
declare noundef range(i32 0, 10) i32 @rust_eh_personality(i32 noundef, i32 noundef, i64 noundef, ptr noundef, ptr noundef) unnamed_addr #0

; core::fmt::num::imp::<impl core::fmt::Display for u64>::fmt
; Function Attrs: nounwind nonlazybind
declare noundef zeroext i1 @"_ZN4core3fmt3num3imp52_$LT$impl$u20$core..fmt..Display$u20$for$u20$u64$GT$3fmt17hb51ab9b48ea05d8aE"(ptr noalias noundef readonly align 8 dereferenceable(8), ptr noalias noundef align 8 dereferenceable(24)) unnamed_addr #0

; core::fmt::num::<impl core::fmt::UpperHex for u64>::fmt
; Function Attrs: nounwind nonlazybind
declare noundef zeroext i1 @"_ZN4core3fmt3num53_$LT$impl$u20$core..fmt..UpperHex$u20$for$u20$u64$GT$3fmt17h3365c8bfc3ad139aE"(ptr noalias noundef readonly align 8 dereferenceable(8), ptr noalias noundef align 8 dereferenceable(24)) unnamed_addr #0

; core::fmt::num::<impl core::fmt::LowerHex for u64>::fmt
; Function Attrs: nounwind nonlazybind
declare noundef zeroext i1 @"_ZN4core3fmt3num53_$LT$impl$u20$core..fmt..LowerHex$u20$for$u20$u64$GT$3fmt17h5cbaba46b1779ae8E"(ptr noalias noundef readonly align 8 dereferenceable(8), ptr noalias noundef align 8 dereferenceable(24)) unnamed_addr #0

; core::fmt::num::imp::<impl core::fmt::Display for usize>::fmt
; Function Attrs: nounwind nonlazybind
declare noundef zeroext i1 @"_ZN4core3fmt3num3imp54_$LT$impl$u20$core..fmt..Display$u20$for$u20$usize$GT$3fmt17h9a4f8e29c7e526f3E"(ptr noalias noundef readonly align 8 dereferenceable(8), ptr noalias noundef align 8 dereferenceable(24)) unnamed_addr #0

; core::fmt::num::<impl core::fmt::UpperHex for usize>::fmt
; Function Attrs: nounwind nonlazybind
declare noundef zeroext i1 @"_ZN4core3fmt3num55_$LT$impl$u20$core..fmt..UpperHex$u20$for$u20$usize$GT$3fmt17hde877d4dd6252471E"(ptr noalias noundef readonly align 8 dereferenceable(8), ptr noalias noundef align 8 dereferenceable(24)) unnamed_addr #0

; core::fmt::num::<impl core::fmt::LowerHex for usize>::fmt
; Function Attrs: nounwind nonlazybind
declare noundef zeroext i1 @"_ZN4core3fmt3num55_$LT$impl$u20$core..fmt..LowerHex$u20$for$u20$usize$GT$3fmt17hc08374d1f02bcbbeE"(ptr noalias noundef readonly align 8 dereferenceable(8), ptr noalias noundef align 8 dereferenceable(24)) unnamed_addr #0

; core::panicking::assert_failed_inner
; Function Attrs: cold minsize noinline noreturn nounwind nonlazybind optsize
declare void @_ZN4core9panicking19assert_failed_inner17h8ef21d0b7efb59abE(i8 noundef range(i8 0, 3), ptr noundef nonnull align 1, ptr noalias noundef readonly align 8 dereferenceable(32), ptr noundef nonnull align 1, ptr noalias noundef readonly align 8 dereferenceable(32), ptr noalias nocapture noundef readonly align 8 dereferenceable(48), ptr noalias noundef readonly align 8 dereferenceable(24)) unnamed_addr #3

; core::fmt::Formatter::debug_tuple
; Function Attrs: nounwind nonlazybind
declare void @_ZN4core3fmt9Formatter11debug_tuple17ha4d9e34ce973ef45E(ptr dead_on_unwind noalias nocapture noundef writable sret([24 x i8]) align 8 dereferenceable(24), ptr noalias noundef align 8 dereferenceable(24), ptr noalias noundef nonnull readonly align 1, i64 noundef) unnamed_addr #0

; core::fmt::builders::DebugTuple::field
; Function Attrs: nounwind nonlazybind
declare noundef align 8 dereferenceable(24) ptr @_ZN4core3fmt8builders10DebugTuple5field17h090e461c162ae9ffE(ptr noalias noundef align 8 dereferenceable(24), ptr noundef nonnull align 1, ptr noalias noundef readonly align 8 dereferenceable(32)) unnamed_addr #0

; core::fmt::builders::DebugTuple::finish
; Function Attrs: nounwind nonlazybind
declare noundef zeroext i1 @_ZN4core3fmt8builders10DebugTuple6finish17h84c7b5697523884aE(ptr noalias noundef align 8 dereferenceable(24)) unnamed_addr #0

; Function Attrs: nounwind nonlazybind
declare noundef i64 @synchronous_observer(ptr noundef) unnamed_addr #0

; core::panicking::assert_failed
; Function Attrs: cold minsize noinline noreturn nounwind nonlazybind optsize
declare void @_ZN4core9panicking13assert_failed17h98690ac06c2fcb54E(i8 noundef range(i8 0, 3), ptr noalias noundef readonly align 8 dereferenceable(8), ptr noalias noundef readonly align 8 dereferenceable(8), ptr noalias nocapture noundef align 8 dereferenceable(48), ptr noalias noundef readonly align 8 dereferenceable(24)) unnamed_addr #3

; std::io::stdio::_print
; Function Attrs: nounwind nonlazybind
declare void @_ZN3std2io5stdio6_print17h83d703bcf3ee60d9E(ptr noalias nocapture noundef align 8 dereferenceable(48)) unnamed_addr #0

; Function Attrs: nounwind nonlazybind
define noundef i32 @main(i32 %0, ptr %1) unnamed_addr #0 {
top:
  %_7.i = alloca [8 x i8], align 8
  %2 = sext i32 %0 to i64
  call void @llvm.lifetime.start.p0(i64 8, ptr nonnull %_7.i)
  store ptr @_ZN9semantics4main17h4cf159ac4b70e563E, ptr %_7.i, align 8
; call std::rt::lang_start_internal
  %_0.i = call noundef i64 @_ZN3std2rt19lang_start_internal17h418648f91f5be3a1E(ptr noundef nonnull align 1 %_7.i, ptr noalias noundef nonnull readonly align 8 dereferenceable(48) @vtable.0, i64 noundef %2, ptr noundef %1, i8 noundef 0) #8
  call void @llvm.lifetime.end.p0(i64 8, ptr nonnull %_7.i)
  %3 = trunc i64 %_0.i to i32
  ret i32 %3
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.start.p0(i64 immarg, ptr nocapture) #7

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.end.p0(i64 immarg, ptr nocapture) #7

attributes #0 = { nounwind nonlazybind "probe-stack"="inline-asm" "target-cpu"="x86-64" }
attributes #1 = { inlinehint nounwind nonlazybind "probe-stack"="inline-asm" "target-cpu"="x86-64" }
attributes #2 = { noinline nounwind nonlazybind "probe-stack"="inline-asm" "target-cpu"="x86-64" }
attributes #3 = { cold minsize noinline noreturn nounwind nonlazybind optsize "probe-stack"="inline-asm" "target-cpu"="x86-64" }
attributes #4 = { mustprogress nofree noinline norecurse nounwind nonlazybind willreturn memory(readwrite, argmem: none, inaccessiblemem: none) "probe-stack"="inline-asm" "target-cpu"="x86-64" }
attributes #5 = { mustprogress nofree norecurse nosync nounwind nonlazybind willreturn memory(none) "probe-stack"="inline-asm" "target-cpu"="x86-64" }
attributes #6 = { mustprogress nofree norecurse nosync nounwind nonlazybind willreturn memory(argmem: read) "probe-stack"="inline-asm" "target-cpu"="x86-64" }
attributes #7 = { mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #8 = { nounwind }
attributes #9 = { noreturn nounwind }

!llvm.module.flags = !{!0, !1, !2}
!llvm.ident = !{!3}

!0 = !{i32 8, !"PIC Level", i32 2}
!1 = !{i32 7, !"PIE Level", i32 2}
!2 = !{i32 2, !"RtLibUseGOT", i32 1}
!3 = !{!"rustc version 1.87.0 (17067e9ac 2025-05-09)"}
!4 = !{}
!5 = !{i64 10442658931874152}
!6 = !{i64 8}
!7 = !{!8, !10}
!8 = distinct !{!8, !9, !"_ZN50_$LT$$LP$U$C$T$RP$$u20$as$u20$core..fmt..Debug$GT$3fmt17h447d8a62b6b5ced6E: %self"}
!9 = distinct !{!9, !"_ZN50_$LT$$LP$U$C$T$RP$$u20$as$u20$core..fmt..Debug$GT$3fmt17h447d8a62b6b5ced6E"}
!10 = distinct !{!10, !9, !"_ZN50_$LT$$LP$U$C$T$RP$$u20$as$u20$core..fmt..Debug$GT$3fmt17h447d8a62b6b5ced6E: %f"}
!11 = !{!8}
!12 = !{!13, !15}
!13 = distinct !{!13, !14, !"_ZN54_$LT$$LP$V$C$U$C$T$RP$$u20$as$u20$core..fmt..Debug$GT$3fmt17hc658658e3a072b17E: %self"}
!14 = distinct !{!14, !"_ZN54_$LT$$LP$V$C$U$C$T$RP$$u20$as$u20$core..fmt..Debug$GT$3fmt17hc658658e3a072b17E"}
!15 = distinct !{!15, !14, !"_ZN54_$LT$$LP$V$C$U$C$T$RP$$u20$as$u20$core..fmt..Debug$GT$3fmt17hc658658e3a072b17E: %f"}
!16 = !{!13}
!17 = !{!18}
!18 = distinct !{!18, !19, !"_ZN4core3fmt3num52_$LT$impl$u20$core..fmt..Debug$u20$for$u20$usize$GT$3fmt17h0cbf09c9eaa03d71E: %f"}
!19 = distinct !{!19, !"_ZN4core3fmt3num52_$LT$impl$u20$core..fmt..Debug$u20$for$u20$usize$GT$3fmt17h0cbf09c9eaa03d71E"}
!20 = !{!21}
!21 = distinct !{!21, !19, !"_ZN4core3fmt3num52_$LT$impl$u20$core..fmt..Debug$u20$for$u20$usize$GT$3fmt17h0cbf09c9eaa03d71E: %self"}
!22 = !{!23}
!23 = distinct !{!23, !24, !"_ZN4core3fmt3num50_$LT$impl$u20$core..fmt..Debug$u20$for$u20$u64$GT$3fmt17h14165b755f66f960E: %f"}
!24 = distinct !{!24, !"_ZN4core3fmt3num50_$LT$impl$u20$core..fmt..Debug$u20$for$u20$u64$GT$3fmt17h14165b755f66f960E"}
!25 = !{!26}
!26 = distinct !{!26, !24, !"_ZN4core3fmt3num50_$LT$impl$u20$core..fmt..Debug$u20$for$u20$u64$GT$3fmt17h14165b755f66f960E: %self"}
!27 = !{!28}
!28 = distinct !{!28, !29, !"_ZN3std2rt10lang_start28_$u7b$$u7b$closure$u7d$$u7d$17h8e61aefbacf3da5dE: %_1"}
!29 = distinct !{!29, !"_ZN3std2rt10lang_start28_$u7b$$u7b$closure$u7d$$u7d$17h8e61aefbacf3da5dE"}
!30 = !{!"branch_weights", !"expected", i32 2000, i32 1}
!31 = !{!"branch_weights", i32 4001, i32 4000000}
