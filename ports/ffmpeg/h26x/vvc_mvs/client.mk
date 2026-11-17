vvc_mv_tests := $(dir $(lastword $(MAKEFILE_LIST)))
vvc_mv_names := round_mv clip_mv mv_scale luma_mv_merge_mode luma_mv_merge_gpm luma_mv_merge_ibc mvp mvp_ibc sb_mv_merge_mode affine_mvp store_sb_mvs store_mv store_mvf store_gpm_mvf update_hmvp no_backward_pred_flag set_mvf set_intra_mvf get_mvf
vvc_mv_rename := $(foreach f,$(vvc_mv_names),-Dff_vvc_$(f)=stock_ff_vvc_$(f))

vvc-mv-client: $(vvc_mv_tests)probe.c $(vvc_mv_tests)client.c $(STOCK_SOURCE)/libavcodec/vvc/mvs.c $(SRC_PATH)/libavcodec/vvc/mvs.c $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -DHAVE_AV_CONFIG_H -I. -I"$(STOCK_SOURCE)" $(vvc_mv_rename) -DMVS_IMPLEMENTATION='"$(STOCK_SOURCE)/libavcodec/vvc/mvs.c"' -DOBSERVE=stock_neighbours -c "$<" -o vvc-mv-stock.o
	$(CC) $(CPPFLAGS) $(CFLAGS) -DHAVE_AV_CONFIG_H -I. -I"$(SRC_PATH)" -DMVS_IMPLEMENTATION='"$(abspath $(SRC_PATH))/libavcodec/vvc/mvs.c"' -DOBSERVE=vive_neighbours -c "$<" -o vvc-mv-checked.o
	$(CC) $(CPPFLAGS) $(CFLAGS) -I. -I"$(SRC_PATH)" -c "$(vvc_mv_tests)client.c" -o vvc-mv-client.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) vvc-mv-stock.o vvc-mv-checked.o vvc-mv-client.o $(FF_EXTRALIBS))
