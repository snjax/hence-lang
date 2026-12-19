# Hence 0.1.0-alpha.1

Локальная исследовательская версия для Linux, Python 3.11+ и Lean 4.35.0 с Lake. Версия Lean закреплена в [lean-toolchain](../lean-toolchain). Для двух примеров не нужны Z3, cvc5 и Anvil. Первая сборка подготавливает модули Lean и может занять несколько минут.

Начните с [языка](language.md), затем откройте [протокол разработки](development.md). Отдельно описаны [границы доверия](trust.md) и [охват с измерениями газа](status.md).

## Проверка поставки

Из каталога с архивом и файлом SHA-256 выполните

```sh
sha256sum -c hence-0.1.0-alpha.1.tar.gz.sha256
tar -xzf hence-0.1.0-alpha.1.tar.gz
cd hence-0.1.0-alpha.1
python3 -B untrusted/alpha.py check
python3 -B untrusted/replay_alpha.py
python3 -B scripts/check_evm_closure.py
python3 -B scripts/check_alpha_closure.py
```

Сверьте контрольную сумму с полученной по доверенному каналу. В `alpha.json` записаны Git-коммит и SHA-256 каждого файла поставки, кроме самого индекса. Из своего репозитория на коммите сборки из `alpha.json` можно дополнительно выполнить `python3 -B untrusted/alpha.py check /путь/к/распакованному/каталогу --against-git`. Команда сверит исходники с HEAD. Для артефактов выполните отдельную проверку по локальным исходникам.

В [trusted](../trusted/README.md) и [untrusted](../untrusted/README.md) находятся физические файлы двух частей поставки. Рабочие пути, например `Hence/EVM/Machine.lean` и `backend/`, используют жёсткие ссылки. Редактирование содержимого по одному пути может менять файл по другому. Для сборки используйте корень поставки, для изменений предпочтительно отдельное рабочее дерево Git.

## Два контрольных примера

| Исходник | Код создания | Исполняемый код | Что воспроизводится |
| --- | ---: | ---: | --- |
| [Claim](../examples/auto/Claim.hence) | 137 байт | 119 байт | Условное списание, событие, типизированный отказ |
| [Count](../examples/fixed/Count.lean) | 107 байт | 78 байт | Чтение и увеличение счётчика, дополнительное постусловие |

`artifacts/Claim` и `artifacts/Count` содержат байты, ABI и материалы доказательств. Для `Count` в `artifacts/CountProof.lean` есть отдельное доказательство `result.total == total + args.n` для успешных вызовов `increase` в проверяемых прямых историях. Из этого утверждения не следует, что вызов всегда успешен.

[Контрольный прогон](../untrusted/replay_alpha.py) проверяет оба пакета по исходникам, пересобирает их, сравнивает байты и ABI, повторяет доказательство для Count и проверяет отказ при замене первого опкода Claim с пересчётом хеша. Полная сборка библиотеки запускается командой `lake build`. В архив входят исходники других профилей и результаты экспериментов. Повторная проверка всех исторических протоколов и всех измерений газа в контрольный прогон альфы не входит.

## Сборка архива из Git

В чистом рабочем дереве выбранного коммита выполните

```sh
mkdir -p .work/alpha
python3 -B scripts/hence.py build examples/auto/Claim.hence .work/alpha/Claim --engine auto
python3 -B scripts/hence.py build examples/fixed/Count.lean .work/alpha/Count --engine fixed
python3 -B scripts/hence.py prove examples/fixed/Count.lean --engine fixed --post increase 'result.total == total + args.n' --package .work/alpha/Count --out .work/alpha/CountProof.lean
python3 -B untrusted/alpha.py pack .work/alpha
```

Упаковщик берёт отслеживаемые файлы из HEAD и два пакета из указанного каталога. Архив и SHA-256 появятся в `dist/`. Проверяйте распакованный результат перед передачей.
