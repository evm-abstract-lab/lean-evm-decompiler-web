# Lean EVM 反编译器网页

独立的 Lean HTTP 服务和浏览器阅读器。反编译算法、HIR、正式文本、证书和来源映射均由 [lean-evm-decompiler](https://github.com/evm-abstract-lab/lean-evm-decompiler) 生成。Lake 在 [lakefile.toml](lakefile.toml) 和 [lake-manifest.json](lake-manifest.json) 中固定依赖版本。

## 本机运行

使用 [lean-toolchain](lean-toolchain) 指定的 Lean 版本。运行下列命令后，直接打开 [返回 1 的字节码示例](http://127.0.0.1:8787/decompiler?source=0x60015f5260205ff3) 即可试用，不需要连接节点。网页资源编译进二进制文件，修改 [web](web) 后需要重新构建并重启。

```sh
lake build
.lake/build/bin/decompile-web
```

[首页](http://127.0.0.1:8787/) 默认查询主网 WETH9。按地址查询时，服务用系统的 `curl` 调用以太坊主网远程过程调用接口（JSON-RPC），默认节点为 `http://127.0.0.1:8545`。可通过 `ETH_RPC_URL` 指定其他节点，命令行接受监听 IPv4 地址和端口。

```sh
ETH_RPC_URL=http://127.0.0.1:8545 .lake/build/bin/decompile-web 127.0.0.1 8787
```

## 从结果追到原始代码

1. 在「运行时字节码」粘贴十六进制代码，或从地址结果点击「查看同一区块的正式产物与来源」。地址查询先取规范区块头，随后按同一哈希并要求 `requireCanonical` 读取代码。若区块失效、原始字节或哈希不符，网页停止关联。
2. 点击高级文本中的语句、值或资源项。右栏按程序计数器（PC）排列，显示对应的高层中间表示（HIR）指令、反汇编和原始字节。点击对应的 HIR、指令或单个字节也可以查找全部相关高级位置。选择下方的关系筛选器查看直接操作、数据依赖或资源检查点。
3. 以「返回 1」为例，点击返回值可看到写入内存的 `MSTORE`、最终的 `RETURN` 以及相关立即数。字节区间采用左闭右开表示，`[1, 2)` 只包含偏移 1。表格按物理指令分行，`PUSH` 的立即数保留在同一行。完整 HIR 的每一个字节槽都保存在下载的 JSON 中。
4. 点击「查看对应 HIR 与证书行」核对本次选择。资源检查点默认折叠，导出的 v1 文件始终是完整的 `formal.text`，保留全部资源规则和原始换行。JSON 下载保留 Lean 输出的整个产物，省去 HTTP 计时外层，并避免浏览器重写大整数。

当产物还含有 `expressionText` 时，左侧优先展示 v2 计算表达式的末行。试用 [计算 3 + 2](http://127.0.0.1:8787/decompiler?source=0x60026003015f5360015ff3) 可以对照 `pack_bytes<uint8>((3 + 2))` 和结果 `0x05`。v2 的终结方式与资源检查点要和 v1 一致，点击末行定位的是 v1 最终值的保守来源。各个子表达式暂时没有独立来源。「导出完整 v2」保存含资源检查点的 `.expr.evm` 全文。

**保证范围**　正式产物使用 Osaka 和 `unrestricted-message` 上下文。「已认证」对应固定版本生产入口返回的 `formal.status = certified`。浏览器检查输入一致性和引用范围，没有在浏览器内运行 Lean 内核。静态来源用于导航，保守关联可能包含额外来源，页面单独显示其状态。可重放的映射仍需与行为正确性分开验收。

遇到当前正式生成尚未覆盖的代码时，页面显示 `hir-only` 的失败原因和 PC，保留 HIR、反汇编和原始字节，并禁用正式文本导出。试用 [截断的 PUSH2](http://127.0.0.1:8787/decompiler?source=0x61ab) 可以看到两个真实字节。

## 原有阅读视图

[地址查询](http://127.0.0.1:8787/?address=0xC02aaA39b223FE8D0A0e5C4F27eAD9083C756Cc2&view=ssa) 保留高亮伪代码、源顺序及静态单赋值（SSA）三个标签页。标签页分别保存折叠状态，「复制代码」复制该视图的全文。行号旁箭头支持 Enter 和空格。阅读上下文允许选择入口 gas 小于 2^64 或不限制入口 gas。内存分析允许选择自适应或完整调用上下文。页面标明分析状态、已处理的上下文、可直接恢复的内存读取以及预算限制。

这些阅读视图与正式文本有独立的语义边界。阅读视图缓存按原始字节码、阅读上下文和内存分析模式区分，命中时显示首次分析耗时。计时不含 RPC 取码和页面绘制。切换阅读选项不会改变正式产物的上下文。

## HTTP 接口

| 请求 | 结果 |
| --- | --- |
| `GET /api/decompile?address=0x…&context=evm64&detail=adaptive` | 规范区块、原始代码、三个阅读视图和分析状态。可选 `context=unrestricted`、`detail=contextual` |
| `POST /api/artifact` | 请求正文为带 `0x` 前缀的小写十六进制字符串，最多 49,152 个代码字节 |
| `GET /api/artifact?source=0x60015f5260205ff3` | 适用于短样例。较长的十六进制输入请使用 POST |
| `GET /api/artifact?address=0x…&blockHash=0x…` | 重新读取指定规范区块的运行时代码，生成同一接口的正式产物 |

产物接口返回 `analysisMs` 和 `artifact`。短样例也可直接从命令行请求。

```sh
curl -fsS -H 'Content-Type: text/plain' --data-binary '0x60015f5260205ff3' \
  http://127.0.0.1:8787/api/artifact
```

## 本地复核与测试

`lake test` 检查 RPC 固定区块、缓存隔离和阅读渲染。命令行工具来自同一固定依赖版本。构建该工具时给 C 编译器提供依赖库中的启动头文件路径。

```sh
lake build
lake test
core="$PWD/.lake/packages/lean_evm_decompiler"
CPATH="$core" lake build @lean_evm_decompiler/decompile
cli="$core/.lake/build/bin/decompile"
```

下载「返回 1」的两份正式文本和 JSON 后，分别以 `result.evm`、`result.expr.evm`、`result.json` 为文件名运行下列命令。复核自己的合约时请使用独立取得的原始字节码。

```sh
"$cli" verify-text result.evm --source 0x60015f5260205ff3
"$cli" verify-text result.expr.evm --source 0x60015f5260205ff3
"$cli" verify result.json --source 0x60015f5260205ff3
```

[浏览器测试](Tests/browser/viewer.test.mjs) 使用本地模拟节点、实际 Lean 服务和 Chromium，覆盖 WETH9、Router02、正式文件的字节一致性、来源双向导航、错误回退和窄屏布局。运行前完成上述构建。已有 Chromium 时可跳过安装步骤，在测试命令前设置 `CHROMIUM_PATH`。

```sh
cd Tests/browser
npm ci
npx playwright-core install --only-shell chromium
npm test
```

## 部署

[用户级 systemd 单元](deploy/lean-evm-viewer.service) 默认仅监听本机。根据需要在 `~/.config/lean-evm-decompiler/viewer.env` 设置 `DECOMPILER_BIND`、`DECOMPILER_PORT` 或 `ETH_RPC_URL`。重新部署后执行 `systemctl --user restart lean-evm-viewer`。

```sh
install -Dm755 .lake/build/bin/decompile-web ~/.local/bin/decompile-web
install -Dm644 deploy/lean-evm-viewer.service ~/.config/systemd/user/lean-evm-viewer.service
systemctl --user daemon-reload
systemctl --user enable --now lean-evm-viewer
```
