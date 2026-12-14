# Сборка контракта и проверка пакета

Из корня проекта запусти три команды. Для первого запуска нужны Python 3.11+ и Lean с Lake из [lean-toolchain](../lean-toolchain).

```sh
python3 scripts/fem.py explain examples/checked/Square.fem
python3 scripts/fem.py build examples/checked/Square.fem .work/Square
python3 scripts/fem.py verify examples/checked/Square.fem .work/Square
```

`explain` показывает выбранный профиль и имена методов. Эта команда проверяет разбор исходника. Возможность собрать контракт и доказать его свойства подтверждает `build`.

`build` помещает пакет в новый каталог после проверки Lean. Укажи свободное имя каталога. В обычном пакете контракта смотри `creation.hex`, `runtime.hex`, `abi.json` и сертификат `.lean`. У каждого профиля свои дополнительные файлы и свои гарантии.

`verify` требует исходный файл из доверенного источника и существующий каталог. Передай утверждённый исходник отдельно, даже если в пакете есть копия. Разбор и повторная проверка привязаны к одним байтам. Изменение пробелов в `.fem` также требует нового сертификата.

## Выбор профиля

[Код выбора](Fem.lean) вызывает штатные парсеры Lean. Профиль определяется содержимым файла. Специализированные профили имеют приоритет. Можно закрепить ожидаемый выбор через `--engine checked`, `--engine inventory`, `--engine ledger` или `--engine auto`. Несовпадение прерывает команду. При ошибке доказательства автоматического перехода на другой профиль нет.

| Профиль | Пример | Что он описывает |
| --- | --- | --- |
| checked | [Square](../examples/checked/Square.fem) | Одно арифметическое выражение с явными проверками промежуточных результатов |
| inventory | [Inventory](../examples/inventory/Inventory.fem) | Именованные остатки, переводы и сохранение суммы |
| ledger | [Credits](../examples/ledgers/Credits.fem) | Балансы аккаунтов, выдача квот и начальное распределение |
| auto | [Reserve](../examples/auto/Reserve.fem) | Кандидат для общей компиляции методов над скалярным состоянием. Поддержка зависит от операций и доступных доказательств |

Для плана связанных развёртываний явно укажи `--engine bundle`. Входом служит [JSON-план с путями к байтам](../FormalEVM/Proof/Bundle/README.md). Перед повторной проверкой нужны исходный план и файлы, на которые он ссылается. Сертификат связей удостоверяет адреса, развёртывание и указанные точки вызова. Спецификации поведения вызываемых контрактов проверяются отдельно.

```sh
python3 scripts/fem.py explain input.json --engine bundle
python3 scripts/fem.py build input.json .work/Release --engine bundle
python3 scripts/fem.py verify input.json .work/Release --engine bundle
```

Для проверки самого интерфейса доступен `python3 scripts/test_fem.py`. Можно ограничить запуск одним профилем, например `python3 scripts/test_fem.py --engine checked`.

Для быстрой проверки выбора профиля без генерации пакетов используй `python3 scripts/test_fem.py --explain-only`.
