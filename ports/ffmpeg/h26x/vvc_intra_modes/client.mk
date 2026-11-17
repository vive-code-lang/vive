vvc_mode_src := $(dir $(lastword $(MAKEFILE_LIST)))client.c
vvc_mode_funcs := get_top_available get_left_available get_mip_size_id nscale_derive need_pdpc ref_filter_flag_derive intra_pred_angle_derive intra_inv_angle_derive wide_angle_mode_mapping
vvc_reference_names := $(foreach f,$(vvc_mode_funcs),-Dff_vvc_$(f)=stock_ff_vvc_$(f))

vvc-mode-client: $(vvc_mode_src) $(STOCK_SOURCE)/libavcodec/vvc/intra_utils.c $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -DHAVE_AV_CONFIG_H -I. -I"$(STOCK_SOURCE)" $(vvc_reference_names) -c "$(STOCK_SOURCE)/libavcodec/vvc/intra_utils.c" -o vvc-mode-stock.o
	$(CC) $(CPPFLAGS) $(CFLAGS) -I. -I"$(SRC_PATH)" -c "$<" -o vvc-mode-client.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) vvc-mode-stock.o vvc-mode-client.o $(FF_EXTRALIBS))
