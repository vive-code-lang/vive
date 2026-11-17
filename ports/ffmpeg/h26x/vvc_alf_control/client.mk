vvc_alf_control_src := $(dir $(lastword $(MAKEFILE_LIST)))client.c
vvc_alf_symbols := sao_copy_ctb_to_hv sao_filter deblock_bs deblock_vertical deblock_horizontal alf_copy_ctu_to_hv alf_filter lmcs_filter
vvc_alf_stock_names := $(foreach f,$(vvc_alf_symbols),-Dff_vvc_$(f)=stock_ff_vvc_$(f))

vvc-alf-control-client: $(vvc_alf_control_src) $(STOCK_SOURCE)/libavcodec/vvc/filter.c $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -DHAVE_AV_CONFIG_H -I. -I"$(STOCK_SOURCE)" $(vvc_alf_stock_names) -c "$(STOCK_SOURCE)/libavcodec/vvc/filter.c" -o vvc-alf-control-stock.o
	$(CC) $(CPPFLAGS) $(CFLAGS) -I. -I"$(SRC_PATH)" -c "$<" -o vvc-alf-control-client.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) vvc-alf-control-stock.o vvc-alf-control-client.o $(FF_EXTRALIBS))
